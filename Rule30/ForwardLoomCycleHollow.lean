import Rule30.ForwardLoomCycleHide

namespace Rule30.ForwardLoom.Cycle

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def pathAHollow : List Set15 :=
  [[2999,7095,11191,19383,23479,27575,31671]]

theorem passAHollow : Walk (closed true) (narrow) (hollow true) :=
  follows pathAHollow (by decide +kernel)

private def pathBHollow : List Set15 :=
  [[171,427,1707,2731,3499,4011,4267,4779,6059,6571,6827,7595,7851,8875,10923,
      11691,12459,12715,13995,14251,14763,15019,16043,16299,16555,16811,17067,18091,19115,19883,
      20395,20651,21163,22443,22955,23211,23979,24235,25003,25259,26283,27307,28587,28843,29099,
      29355,30379,30635,31147,31403,32171,32427,32683]]

theorem passBHollow : Walk (closed false) (narrow) (hollow false) :=
  follows pathBHollow (by decide +kernel)

end Rule30.ForwardLoom.Cycle
