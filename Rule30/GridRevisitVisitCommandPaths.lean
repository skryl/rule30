import Rule30.GridRevisitVisitCommandPaths0
import Rule30.GridRevisitVisitCommandPaths1
import Rule30.GridRevisitVisitCommandPaths2
import Rule30.GridRevisitVisitCommandPaths3
import Rule30.GridRevisitVisitCommandPaths4
import Rule30.GridRevisitVisitCommandPaths5

namespace Rule30.Grid.Revisit.Visit.Command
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

theorem instruction (u : Opcode) :
    Works (Field.register true) (Field.register true++payload u) (plate u) 13 := by
  obtain ⟨v,l⟩ := u
  have e : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage2.follow (stage3.follow (stage4.follow (stage5.follow (stage6.follow (stage7.follow (stage8.follow (stage9.follow (stage10.follow (stage11.follow (stage12.follow (stage13.follow (stage14))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage15.follow (stage16.follow (stage17.follow (stage18.follow (stage19.follow (stage20.follow (stage21.follow (stage22.follow (stage23.follow (stage24.follow (stage25.follow (stage26.follow (stage27))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage2.follow (stage3.follow (stage4.follow (stage5.follow (stage6.follow (stage28.follow (stage29.follow (stage30.follow (stage31.follow (stage32.follow (stage33.follow (stage34.follow (stage35))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage36.follow (stage37.follow (stage38.follow (stage39.follow (stage40.follow (stage41.follow (stage42.follow (stage43.follow (stage44.follow (stage45.follow (stage46.follow (stage47.follow (stage48))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage49.follow (stage50.follow (stage51.follow (stage52.follow (stage53.follow (stage54.follow (stage55.follow (stage56.follow (stage57.follow (stage58.follow (stage59.follow (stage60.follow (stage61.follow (stage62))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage15.follow (stage16.follow (stage17.follow (stage63.follow (stage64.follow (stage65.follow (stage66.follow (stage67.follow (stage68.follow (stage69.follow (stage70.follow (stage71.follow (stage72))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage49.follow (stage50.follow (stage51.follow (stage52.follow (stage73.follow (stage74.follow (stage75.follow (stage76.follow (stage77.follow (stage78.follow (stage79.follow (stage80.follow (stage81.follow (stage82))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage2.follow (stage3.follow (stage4.follow (stage5.follow (stage6.follow (stage83.follow (stage84.follow (stage85.follow (stage86.follow (stage87.follow (stage88.follow (stage89.follow (stage90))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage49.follow (stage50.follow (stage51.follow (stage52.follow (stage53.follow (stage54.follow (stage55.follow (stage56.follow (stage57.follow (stage91.follow (stage92.follow (stage93.follow (stage94.follow (stage95))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage96.follow (stage97.follow (stage98.follow (stage99.follow (stage50.follow (stage100.follow (stage101.follow (stage102.follow (stage103.follow (stage104.follow (stage105.follow (stage106.follow (stage107.follow (stage108.follow (stage109))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage15.follow (stage16.follow (stage17.follow (stage63.follow (stage64.follow (stage65.follow (stage110.follow (stage111.follow (stage112.follow (stage113.follow (stage114.follow (stage115.follow (stage116))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage15.follow (stage16.follow (stage17.follow (stage63.follow (stage117.follow (stage118.follow (stage119.follow (stage120.follow (stage121.follow (stage122.follow (stage123.follow (stage124.follow (stage125))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage15.follow (stage16.follow (stage17.follow (stage63.follow (stage117.follow (stage126.follow (stage127.follow (stage128.follow (stage129.follow (stage130.follow (stage131.follow (stage132.follow (stage133))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage134.follow (stage135.follow (stage136.follow (stage137.follow (stage138.follow (stage139.follow (stage140.follow (stage141.follow (stage142.follow (stage143.follow (stage144.follow (stage145.follow (stage146.follow (stage147.follow (stage148))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage2.follow (stage3.follow (stage4.follow (stage149.follow (stage150.follow (stage6.follow (stage83.follow (stage84.follow (stage151.follow (stage152.follow (stage153.follow (stage154.follow (stage155))))))))))))))) hn h d a
  · intro x s n hn h d a
    exact (stage0.follow (stage1.follow (stage2.follow (stage3.follow (stage4.follow (stage5.follow (stage6.follow (stage83.follow (stage156.follow (stage157.follow (stage158.follow (stage159.follow (stage160.follow (stage161.follow (stage162))))))))))))))) hn h d a

end Rule30.Grid.Revisit.Visit.Command
