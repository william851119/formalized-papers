import ConvexHoles.SignatureProof
import ConvexHoles.WedgeExhaustion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ConvexHoles.ABH.L15S5R4
check_divided_signature Proof 15 5 4 0 2493 "certificates/abh15-5-4.signcert"
check_wedge_exhaustion Proof 15 5 4 2889 "certificates/abh15-5-4.signcert"
check_divided_signature Proof 15 5 4 2494 6000 "certificates/abh15-5-4.signcert"
end ConvexHoles.ABH.L15S5R4
