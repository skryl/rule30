import Rule30.ForwardLoomCycleHollow

namespace Rule30.ForwardLoom.Cycle

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def pathAReturn : List Set15 :=
  [[3577,7673,11769,19961,24057,28153,32249]]

theorem passAReturn : Walk (hollow true) (openUp) (returning true) :=
  follows pathAReturn (by decide +kernel)

private def pathBReturn : List Set15 :=
  [[429,685,1709,2733,3757,4013,4781,6061,6573,6829,7853,8877,10925,11949,12717,
      12973,13997,14253,14765,15021,16045,16301,16813,17069,18093,19117,20141,20397,21165,22445,
      22957,23213,24237,25005,25261,26285,27309,28333,28589,29101,29357,30381,30637,31149,31405,
      32429,32685]]

theorem passBReturn : Walk (hollow false) (openUp) (returning false) :=
  follows pathBReturn (by decide +kernel)

end Rule30.ForwardLoom.Cycle
