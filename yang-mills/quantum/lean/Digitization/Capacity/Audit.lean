import Digitization.Capacity.ReplicaTrace
import Digitization.Capacity.RegisterGrowth
import Digitization.Capacity.TraceTests

open Digitization.Capacity

example : RegisterUpper := finite_register_upper
example : RegisterLower := finite_register_lower
example : SpectralRegister := spectral_register
example : CoherentTail := coherent_tail
example : ThresholdLimit := threshold_limit
example : RegisterGrowth := register_growth
example : ReplicaInversion := replica_inversion
example : ReplicaTransfer := replica_transfer
example : SmallErrorGrowth := small_error_growth
example : RegisterProtocol := register_protocol
example : EnsembleTests := ensemble_tests
example : TraceTests := trace_tests
example : TraceCriterion := trace_criterion

#print axioms Digitization.Capacity.loss_bounds
#print axioms Digitization.Capacity.loss_mono
#print axioms Digitization.Capacity.threshold_spec
#print axioms Digitization.Capacity.finite_register_upper
#print axioms Digitization.Capacity.register_overlap
#print axioms Digitization.Capacity.finite_register_lower
#print axioms Digitization.Capacity.spectral_register
#print axioms Digitization.Capacity.flagged_test
#print axioms Digitization.Capacity.coherent_tail
#print axioms Digitization.Capacity.threshold_limit
#print axioms Digitization.Capacity.above_threshold
#print axioms Digitization.Capacity.register_growth
#print axioms Digitization.Capacity.replica_inversion
#print axioms Digitization.Capacity.replica_transfer
#print axioms Digitization.Capacity.small_error_growth
#print axioms Digitization.Capacity.register_protocol
#print axioms Digitization.Capacity.ensemble_tests
#print axioms Digitization.Capacity.trace_tests
#print axioms Digitization.Capacity.trace_criterion
