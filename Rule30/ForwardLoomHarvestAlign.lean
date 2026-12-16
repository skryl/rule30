import Rule30.ForwardLoomHarvestFlags

namespace Rule30.ForwardLoom.Harvest
open Cycle

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def pathclear : List Set15 :=
  [[2731,6827,10923,19115,23211,27307,31403],
   [2728,6824,10920,19112,23208,27304,31400],
   [2733,6829,10925,19117,23213,27309,31405],
   [2724,6820,10916,19108,23204,27300,31396],
   [2750,6846,10942,19134,23230,27326,31422],
   [2690,6786,10882,19074,23170,27266,31362],
   [2759,6855,10951,19143,23239,27335,31431]]

theorem passclear : Walk clear align (home false) :=
  follows pathclear (by decide +kernel)

end Rule30.ForwardLoom.Harvest
