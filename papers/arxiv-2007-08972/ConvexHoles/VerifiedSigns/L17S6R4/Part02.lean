import ConvexHoles.VerifiedSigns.L17S6R4.Part01
import ConvexHoles.WedgeExhaustion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ConvexHoles.ABH.L17S6R4
check_divided_signature Proof 17 6 4 6000 6150 "certificates/abh17-6-4.signcert"
check_wedge_exhaustion Proof 17 6 4 7501 "certificates/abh17-6-4.signcert"
check_divided_signature Proof 17 6 4 6151 12000 "certificates/abh17-6-4.signcert"
end ConvexHoles.ABH.L17S6R4
