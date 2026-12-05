SHELL := /bin/bash
CXX := g++
OPT ?= 1
CXXFLAGS := -std=c++23 -O$(OPT) -g1 -Wall -Wextra -DLOCAL -D_GLIBCXX_DEBUG \
            -fsanitize=address,undefined -fno-omit-frame-pointer
# 若系統有安裝 mold 或 lld，取消下面其中一行的註解可再加速連結：
# LDFLAGS := -fuse-ld=mold
# LDFLAGS := -fuse-ld=lld

PCH_DIR := .pch
PCH_H   := $(PCH_DIR)/bits/stdc++.h
PCH_GCH := $(PCH_H).gch

P ?= A
IN ?= 1.in

.PHONY: run bt clean clean-pch

run: $(P)
	@set -o pipefail; \
	ASAN_OPTIONS=handle_abort=1:detect_leaks=0 ./$(P) < $(IN) 2>&1 | awk ' \
		/\/usr\/include\/c\+\+\/.*\/debug\/|AddressSanitizer:DEADLYSIGNAL|==[0-9]+==ERROR:/ { err=1 } \
		!err { print; fflush(); next } \
		/^Error:/ { msg=1 } \
		msg { if (/^$$/) msg=0; else print; next } \
		/==[0-9]+==ERROR:/ && !/ABRT/ { sub(/^==[0-9]+==/, ""); print; next } \
		/^(READ|WRITE) of size / { print; next } \
		/^(freed|previously allocated) by / { frames=0; print $$0; next } \
		/^[[:space:]]*#[0-9]+/ && (/$(P)\.cpp:[0-9]+/ || /\.hpp:[0-9]+/) { \
			if (++frames <= 8) { sub(/0x[0-9a-f]+ in /, ""); print "  ->" $$0 } \
			else if (frames == 9) { print "  -> ... (more frames omitted)" } \
		} \
	'

bt: $(P)
	gdb -batch -ex "run < $(IN)" -ex "bt" ./$(P)

$(PCH_GCH):
	@mkdir -p $(dir $@)
	@echo '#include <bits/stdc++.h>' > $(PCH_DIR)/gen.h
	$(CXX) $(CXXFLAGS) -x c++-header $(PCH_DIR)/gen.h -o $@
	@rm -f $(PCH_DIR)/gen.h

%: %.cpp $(PCH_GCH)
	$(CXX) $(CXXFLAGS) -I$(PCH_DIR) $(LDFLAGS) -o $@ $<

clean:
	rm -f $(basename $(wildcard *.cpp))

clean-pch:
	rm -rf $(PCH_DIR)