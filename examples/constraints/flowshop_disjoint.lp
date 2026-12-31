% Flow shop in which each machine can process the tasks in a different order.
% Compare with flowshop.lp, where all machines use the same order.
%
% duration\2 and horizon\0 are functions of funasp. start(T,M), the time at which
% task T starts on machine M, and end are integer variables of clingcon.
% Based on examples/flowshop/fsG.lp of clingcon.

machine(1..2).
task(a;b;c).

&int { duration\2, horizon\0 }.
duration(a,1) := 3.    duration(a,2) := 4.
duration(b,1) := 1.    duration(b,2) := 6.
duration(c,1) := 5.    duration(c,2) := 5.

% Running the tasks one after the other takes this long.
horizon := #sum { duration(T,M),T,M : task(T), machine(M) }.

&dom { 0..horizon } = start(T,M) :- task(T), machine(M).

% A task ends on a machine before it starts on the next one.
&sum { start(T,M); duration(T,M) } <= start(T,M+1) :- task(T), machine(M), machine(M+1).

% The processing times of the tasks do not overlap on a machine.
&disjoint { start(T,M)@duration(T,M) : task(T) } :- machine(M).

&sum { start(T,M); duration(T,M) } <= end :- task(T), machine(M).
&minimize { end }.

#show horizon\0.
