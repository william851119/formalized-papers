import ConvexHoles.SignatureProof
import ConvexHoles.WedgeExhaustion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ConvexHoles.ABH.L15S5R5
check_divided_signature Proof 15 5 5 0 5410 "certificates/abh15-5-5.signcert"
check_wedge_exhaustion Proof 15 5 5 6081 "certificates/abh15-5-5.signcert"
check_divided_signature Proof 15 5 5 5411 6000 "certificates/abh15-5-5.signcert"
end ConvexHoles.ABH.L15S5R5
