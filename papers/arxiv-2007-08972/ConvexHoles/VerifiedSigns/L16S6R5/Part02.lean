import ConvexHoles.VerifiedSigns.L16S6R5.Part01
import ConvexHoles.WedgeExhaustion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ConvexHoles.ABH.L16S6R5
check_divided_signature Proof 16 6 5 6000 9869 "certificates/abh16-6-5.signcert"
check_wedge_exhaustion Proof 16 6 5 11521 "certificates/abh16-6-5.signcert"
check_divided_signature Proof 16 6 5 9870 12000 "certificates/abh16-6-5.signcert"
end ConvexHoles.ABH.L16S6R5
