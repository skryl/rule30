import Rule30.TwoFeedbackRear

/-!
A 128-command prefix brings a rear signal back to PC when selected.
All eight initial packets return with two copies of the selected bit.
-/
namespace Rule30.Two.Feedback.Control.Rear.Read
open Recurrent Recurrent.Line

private def chunk0 : List Nat := [
  435664,281171,288807,514055,235267,95906,348582,513991,
  289101,513660,376975,472702,110749,316156,359076,363484]

private def chunk1 : List Nat := [
  208172,433831,177602,304250,107132,169643,494935,152697,
  364181,99706,443108,292178,354425,470857,134313,332293]

private def chunk2 : List Nat := [
  475477,288849,450154,421032,312040,310531,364815,60060,
  288950,473160,518980,269787,192136,171481,281271,374881]

private def chunk3 : List Nat := [
  489596,143843,492011,240529,470819,233328,79227,315871,
  219275,461704,85974,115959,102867,282255,441801,438259]

private def chunk4 : List Nat := [
  391323,278357,387708,381140,437649,370680,171974,231404,
  370784,433098,174174,443274,349948,114000,447848,419722]

private def chunk5 : List Nat := [
  453634,382260,456920,452570,104458,222579,322018,313937,
  507337,115706,494780,332449,350672,108416,169116,391401]

private def chunk6 : List Nat := [
  272551,280358,188850,362256,244782,360150,373053,33412,
  435300,280728,391010,21656,242109,398522,350528,275802]

private def chunk7 : List Nat := [
  492686,161822,173314,330337,495826,314244,465258,154969,
  374809,308399,99378,108857,421092,520504,288629,134982]

def codes := chunk0++chunk1++chunk2++chunk3++chunk4++chunk5++chunk6++chunk7

def tape (y : Row) := Dense.load codes (Line.clock 174 y)

private theorem safe0 : chunk0.all Dense.safe=true := by decide +kernel
private theorem safe1 : chunk1.all Dense.safe=true := by decide +kernel
private theorem safe2 : chunk2.all Dense.safe=true := by decide +kernel
private theorem safe3 : chunk3.all Dense.safe=true := by decide +kernel
private theorem safe4 : chunk4.all Dense.safe=true := by decide +kernel
private theorem safe5 : chunk5.all Dense.safe=true := by decide +kernel
private theorem safe6 : chunk6.all Dense.safe=true := by decide +kernel
private theorem safe7 : chunk7.all Dense.safe=true := by decide +kernel

theorem safe : codes.all Dense.safe=true := by
  simp only [codes,List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7]
  rfl

end Rule30.Two.Feedback.Control.Rear.Read
