import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceShared
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard2

/-!
A single fixed bridge restores both admission markers and retains both counts.
The 2,619-ray HOLD record is followed by three 3,493-ray Turn records.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

open Twin.Front2

private def renew0 : Forward.Track := [
  ⟨1,2,(digits "212002120020212"),(digits "2020")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "12122")⟩,
  ⟨5,6,(digits "021202021212121"),(digits "222")⟩,
  ⟨1,1,(digits "200202122120021"),(digits "0202")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "12121")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "122120")⟩,
  ⟨25,20,(digits "210212020212121"),(digits "122202")⟩,
  ⟨5,6,(digits "020212121210212"),(digits "22120")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "021222")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "12121")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "12120")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "021")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "222")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "0202")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "12121")⟩,
  ⟨1,1,(digits "212212002120020"),(digits "122120")⟩]

private theorem renew0_ok : Forward.inspect (digits "212212002120020") (digits "122120")
    renew0 (Twin.bits 2 >>> 1964) 1324 (digits "121212102120202") (digits "0121")=true := by
  decide +kernel

private def renew16 : Forward.Track := [
  ⟨25,20,(digits "021212121021202"),(digits "1222021")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "221200")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "0212222")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "1212120")⟩,
  ⟨5,5,(digits "021202021212121"),(digits "1212002")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "02120")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "222021")⟩,
  ⟨1,1,(digits "002021221200212"),(digits "0202002")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "12121202")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "1221200121")⟩,
  ⟨25,20,(digits "102120202121212"),(digits "122202121")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "20012201")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0121202020")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2020200121")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "1212220212202")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "212120202121")⟩]

private theorem renew16_ok : Forward.inspect (digits "021200202122120") (digits "212120202121")
    renew16 (Twin.bits 2 >>> 2114) 1425 (digits "212212002120020") (digits "122120")=true := by
  decide +kernel

private def renew32 : Forward.Track := [
  ⟨7,6,(digits "212121021202021"),(digits "0121202001")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202020000")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "12122202121")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "2220212122")⟩,
  ⟨1,1,(digits "002021221200212"),(digits "02020021220")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "12121202001")⟩,
  ⟨5,5,(digits "020212121210212"),(digits "12120021220")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "021202021")⟩,
  ⟨7,7,(digits "212020212121210"),(digits "020122202")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202020200")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012200")⟩,
  ⟨5,3,(digits "121212102120202"),(digits "12012121")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "2012122")⟩,
  ⟨5,4,(digits "202121212102120"),(digits "0202021")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20212121")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "01220002")⟩]

private theorem renew32_ok : Forward.inspect (digits "021212121021202") (digits "01220002")
    renew32 (Twin.bits 2 >>> 2284) 1544 (digits "021200202122120") (digits "212120202121")=true := by
  decide +kernel

private def renew48 : Forward.Track := [
  ⟨5,3,(digits "121021202021212"),(digits "1201212121")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "20121221")⟩,
  ⟨5,4,(digits "212121021202021"),(digits "0202021201")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021212122")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "012200020")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2021212122")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "0202120021")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2021222201")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "0122002")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "020212122")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202122121")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "01220121")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212002")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0202120021")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2021222201")⟩]

private theorem renew48_ok : Forward.inspect (digits "202122120021200") (digits "2021222201")
    renew48 (Twin.bits 2 >>> 2442) 1652 (digits "021212121021202") (digits "01220002")=true := by
  decide +kernel

private def renew64 : Forward.Track := [
  ⟨25,19,(digits "020212121210212"),(digits "012200212")⟩]

private theorem renew64_ok : Forward.inspect pulse (lead false)
    renew64 (Twin.bits 2 >>> 2592) 1751 (digits "202122120021200") (digits "2021222201")=true := by
  decide +kernel

private def path : Forward.Track :=
  (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++(strip11++(renew0++(renew16++(renew32++(renew48++renew64))))))))))))))))

private theorem longOk : Forward.inspect pulse (lead false) path (Twin.bits 2) 0 pulse [cold]=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    (Forward.join strip5_ok
    (Forward.join strip6_ok
    (Forward.join strip7_ok
    (Forward.join strip8_ok
    (Forward.join strip9_ok
    (Forward.join strip10_ok
    (Forward.join strip11_ok
    (Forward.join renew0_ok
    (Forward.join renew16_ok
    (Forward.join renew32_ok
    (Forward.join renew48_ok
    renew64_ok))))))))))))))))

variable {x s : Tape} {n B i j m r k : Nat} {a b : Bool}

theorem hold (l : 2≤n) (h : Retained x n i (j+1) b) (w : Window x n 2619 (Twin.word 2)) :
    Pair x (n+2619) (lead false) endMark (i+118) (j+1+21) := by
  have v := Choice.strip h.rear
  have u := (Short.extra v).1
  have e := Twin.ahead.mpr ⟨u,h.front⟩
  have g : Primed x n pulse (15*i) [cold] :=
    ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) u).1,e.train,e.mark⟩
  exact ⟨Turn.advance l longOk rfl rfl g w,(Stream.card2 l h.front v w).2⟩

def bridge := Rec.concat (Twin.word 2) 2619
  (Turn.supply 3 (Rec.concat Double.stem.testBit 130 (fun _ => false)))
def seed (m : Nat) := stock m bridge
def span (m : Nat) := 20109+1687*m
def padding (m : Nat) := 169+12*m

private theorem restore
    (h : Retained x n i (j+1) b) (l : 2≤n) (d : drop x n=bridge)
    (z : r≤j+1+111) (s : Tape) :
    Reread.Ready (Double.prepare x (n+13098) r s) (n+13098)
      (i+595+r) (j+1+111-r) false s := by
  obtain ⟨a,d⟩ := Stage.unpack d
  obtain ⟨u,d⟩ := Stage.unpack d
  obtain ⟨v,d⟩ := Stage.unpack d
  obtain ⟨w,d⟩ := Stage.unpack d
  have t := (Stage.unpack d).1
  have p := hold l h a
  have q := Turn.next (by omega) p u
  have g := Turn.next (by omega) q v
  have c := Turn.next (by omega) g w
  have e := extended (primed q.backward v) w
  have f := widened (extended (primed p.backward u) v) w
  have u' := Double.prepared (by omega) c z t s
  exact ⟨⟨u',rewind e z s⟩,rewind f z s⟩

/-- The phase and all the records are independent of the register contents.
The rear must have sufficient credit for the chosen phase. -/
theorem adapter (p : Reread.Ready x n (B+i) j a (seed m))
    (z : r≤behind m+update j m+111) (s : Tape) :
    Reread.Ready (Double.prepare (steps x 28) (n+span m) r s) (n+span m)
      (B+914+76*m+credit i j+r) (behind m+update j m+111-r) false s := by
  obtain ⟨h,d⟩ := staged p
  have pos : 0<behind m+update j m := by unfold behind;omega
  obtain ⟨j',eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq,Nat.add_comm 1 j'] at h z ⊢
  have v := restore h (by unfold cut;omega) d z s
  rw [show n+span m=cut n m+13098 by unfold span cut;omega,
    show B+914+76*m+credit i j+r=B+319+credit i j+76*m+595+r by omega]
  exact v

theorem again (p : Reread.Ready x n (B+i) j a (seed 1)) (l : Rear.cost j≤i) (s : Tape) :
    Reread.Ready (Double.prepare (steps x 28) (n+21796) 181 s) (n+21796)
      (B+1172+(i-Rear.cost j)) (j-1) false s := by
  have z : behind 1+update j 1+111=181+(j-1) := by
    cases j <;> simp [behind,update] <;> omega
  have v := adapter p (r:=181) (by omega) s
  rw [z,Nat.add_sub_cancel_left] at v
  rw [show B+1172+(i-Rear.cost j)=B+914+76*1+credit i j+181 by
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega]
  exact v

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
