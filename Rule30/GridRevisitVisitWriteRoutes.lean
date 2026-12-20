import Rule30.GridRevisitVisitWriteLinks0
import Rule30.GridRevisitVisitWriteLinks1
import Rule30.GridRevisitVisitWriteLinks2
import Rule30.GridRevisitVisitWriteLinks3
import Rule30.GridRevisitVisitWriteLinks4
import Rule30.GridRevisitVisitWriteLinks5

namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

theorem route (u : Command.Opcode) :
    Works (Field.register true) (payload u) (plate u) (count u) := by
  obtain ⟨v,l⟩ := u
  have e : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage15.follow (Command.stage16.follow (Command.stage17.follow (link3.follow (link4.follow (link5.follow (link6.follow (link7.follow (link8.follow (link9.follow (link10.follow (link11.follow (link12.follow (link13.follow (link14.follow (link15.follow (link16.follow (link17.follow (link18))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (link19.follow (link19.follow (Command.stage134.follow (link20.follow (link21.follow (link22.follow (link23.follow (link24.follow (link25.follow (link26.follow (link27.follow (link28.follow (link29.follow (link30.follow (link31.follow (link32.follow (link33.follow (link34.follow (link35.follow (link36.follow (link37))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage134.follow (link20.follow (link21.follow (link22.follow (link23.follow (link24.follow (link25.follow (link26.follow (link38.follow (link39.follow (link40.follow (link41.follow (link42.follow (link43.follow (link44.follow (link45.follow (link46.follow (link47.follow (link48.follow (link49.follow (link50))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (Command.stage40.follow (Command.stage41.follow (Command.stage42.follow (Command.stage43.follow (link51.follow (link52.follow (link53.follow (link54.follow (link55.follow (link56.follow (link57.follow (link58.follow (link59.follow (link60.follow (link61))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (link62.follow (link63.follow (link64.follow (link65.follow (link66.follow (link67.follow (link68.follow (link69.follow (link70.follow (link71.follow (link72.follow (link73.follow (link74.follow (link75.follow (link76))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage0.follow (Command.stage49.follow (link77.follow (link78.follow (link79.follow (link80.follow (link81.follow (link19.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (Command.stage40.follow (Command.stage41.follow (link82.follow (link83.follow (link84.follow (link85.follow (link86.follow (link87.follow (link88.follow (link89.follow (link90))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage134.follow (link20.follow (link21.follow (link91.follow (link92.follow (link93.follow (link94.follow (link95.follow (link79.follow (link80.follow (link81.follow (Command.stage0.follow (Command.stage1.follow (Command.stage2.follow (Command.stage3.follow (Command.stage4.follow (Command.stage5.follow (Command.stage6.follow (Command.stage28.follow (link96.follow (link97.follow (link98.follow (link99.follow (link100.follow (link101))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage15.follow (Command.stage16.follow (Command.stage17.follow (link3.follow (link4.follow (link5.follow (link6.follow (link7.follow (link8.follow (link9.follow (link10.follow (link11.follow (link12.follow (link102.follow (link103.follow (link104.follow (link105.follow (link106.follow (link107))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (link19.follow (link19.follow (link19.follow (Command.stage0.follow (Command.stage49.follow (Command.stage50.follow (Command.stage51.follow (Command.stage52.follow (Command.stage53.follow (Command.stage54.follow (link108.follow (link109.follow (link110.follow (link111.follow (link112.follow (link113.follow (link114.follow (link115.follow (link116.follow (link117.follow (link118.follow (link119.follow (link120.follow (link121.follow (link122))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage0.follow (Command.stage49.follow (link77.follow (link78.follow (link79.follow (link123.follow (link124.follow (link125.follow (link126.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (link127.follow (link128.follow (link129.follow (link130.follow (link131.follow (link132.follow (link133.follow (link134))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage0.follow (Command.stage49.follow (link77.follow (link78.follow (link79.follow (link80.follow (link81.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (Command.stage40.follow (Command.stage41.follow (link82.follow (link135.follow (link136.follow (link137.follow (link138.follow (link139.follow (link140.follow (link141.follow (link142.follow (link143))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (link19.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (link127.follow (link128.follow (link129.follow (link144.follow (link145.follow (link146.follow (link147.follow (link148.follow (link149.follow (link150.follow (link151.follow (link152.follow (link153.follow (link154))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage134.follow (link20.follow (link21.follow (link91.follow (link92.follow (link93.follow (link94.follow (link95.follow (link79.follow (link80.follow (link81.follow (Command.stage134.follow (link20.follow (link21.follow (link91.follow (link155.follow (link156.follow (link157.follow (link158.follow (link159.follow (link160.follow (link161.follow (link162.follow (link163.follow (link164))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (Command.stage0.follow (Command.stage1.follow (Command.stage36.follow (Command.stage37.follow (Command.stage38.follow (Command.stage39.follow (Command.stage40.follow (link165.follow (link166.follow (link167.follow (link168.follow (link169.follow (link170.follow (link171.follow (link172.follow (link173.follow (link174.follow (link175.follow (link176.follow (link177.follow (link178))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage96.follow (link0.follow (link1.follow (link2.follow (link19.follow (Command.stage0.follow (Command.stage1.follow (Command.stage15.follow (Command.stage16.follow (Command.stage17.follow (Command.stage63.follow (Command.stage117.follow (link179.follow (link180.follow (link181.follow (link182.follow (link183.follow (link184.follow (link185.follow (link186.follow (link187.follow (link188.follow (link189.follow (link190.follow (link191))))))))))))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (Command.stage0.follow (Command.stage49.follow (link77.follow (link78.follow (link79.follow (link80.follow (link81.follow (link19.follow (Command.stage134.follow (link20.follow (link21.follow (link91.follow (link155.follow (link156.follow (link157.follow (link158.follow (link192.follow (link193.follow (link194.follow (link195.follow (link196.follow (link197.follow (link198.follow (link199.follow (link200))))))))))))))))))))))))) hn h d a

end Rule30.Grid.Revisit.Visit.Write
