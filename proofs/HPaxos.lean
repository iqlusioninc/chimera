import HPaxos.Main
import HPaxos.Examples

-- The build prints the axioms behind each result. Only Lean's standard ones may appear.
#print axioms HPaxos.self_agreement
#print axioms HPaxos.cross_agreement
#print axioms HPaxos.Graph.quorums_intersect
#print axioms HPaxos.Graph.cross_quorums_intersect
#print axioms HPaxos.Graph.plain_valid
#print axioms HPaxos.Graph.lowOverlap_valid
#print axioms HPaxos.Graph.connected_of_maxDepth_one
#print axioms HPaxos.Graph.separable_of_maxDepth_two
#print axioms HPaxos.Examples.good_decides
#print axioms HPaxos.Examples.depth_one_forks
#print axioms HPaxos.Examples.depth_two_waits
#print axioms HPaxos.Examples.low_valid
#print axioms HPaxos.Examples.low_not_plain
#print axioms HPaxos.Examples.low_commits
#print axioms HPaxos.Examples.low_aborts_alone
#print axioms HPaxos.Examples.two_aborts_fork
