% Permutation flow shop: every task runs on machine 1, then on machine 2, and so
% on. All machines process the tasks in the same order. Find an order in which
% the last task ends as early as possible.
%
% duration\2 and task_at\1 are functions of funasp. start(I,M), the time at which
% the I-th task starts on machine M, and end are integer variables of clingcon.
% Based on examples/flowshop of clingcon.

machine(1..2).
task(a;b;c).

&int { duration\2 }.
duration(a,1) := 3.    duration(a,2) := 4.
duration(b,1) := 1.    duration(b,2) := 6.
duration(c,1) := 5.    duration(c,2) := 5.

% Select an order: task_at(I) is the I-th task.
position(1..N) :- N = #count { T : task(T) }.
task_at(I) := #some { T : task(T) } :- position(I).
:- task_at(I) = task_at(J), I < J.

&sum { start(I,M) } >= 0 :- position(I), machine(M).

% A task ends on a machine before it starts on the next one.
&sum { start(I,M); duration(task_at(I),M) } <= start(I,M+1) :- position(I), machine(M), machine(M+1).

% A task ends on a machine before the next task starts there.
&sum { start(I,M); duration(task_at(I),M) } <= start(I+1,M) :- position(I), position(I+1), machine(M).

&sum { start(I,M); duration(task_at(I),M) } <= end :- position(I), machine(M).
&minimize { end }.

#show task_at\1.
