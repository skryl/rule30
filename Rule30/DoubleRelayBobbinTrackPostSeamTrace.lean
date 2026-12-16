import Rule30.DoubleRelayBobbinTrackPostSeamWitness
import Rule30.Odometer

/-! The rightmost mismatch against the endless supply lies at
the same signed offset from the seam, after any number of hops.
Its location is obtained by one bounded search at the sink. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000

def diff (i : Nat) := Sink.west (-1-↑i) ^^ control 0 (-1-↑i)
def offset : Int := -1-↑(Odometer.first diff 20001)

theorem range : -20002≤offset ∧ offset<0 := by
  have f := (Odometer.first_spec diff 20001).1
  unfold offset
  omega

theorem suffix (j : Int) (l : offset<j) (r : j<0) :
    Sink.west j=control 0 j := by
  have p := (Odometer.first_spec diff 20001).2.1 (-1-j).toNat (by unfold offset at l;omega)
  rw [diff,show (-1:Int)-↑(-1-j).toNat=j by omega] at p
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ p

theorem split : Sink.west offset≠control 0 offset := by
  intro e
  have p := (Odometer.first_spec diff 20001).2.2
    (show diff (Odometer.first diff 20001)=false by change (_ ^^ _)=false;rw [←offset,e,Bool.xor_self])
  have h : offset= -20002 := by unfold offset;omega
  apply differs
  intro j l r
  rcases show j=offset ∨ offset<j by omega with a|a
  · subst j;exact e
  exact suffix _ a r

def seam (k : Nat) : Int := -64361*(k:Int)

theorem steady (k : Nat) {y : Row} (j : Int) (l : seam k≤j) (r : j<0) :
    prepare 0 k y j=control 0 j := by
  rw [Courier.control,if_pos r]
  apply stable _ _ _ _ r
  · unfold seam at l
    rw [show period 0=64360 by rfl]
    omega
  rw [Nat.mul_succ]
  have a := Nat.div_add_mod (-j).toNat (period 0+1)
  have b := Nat.mod_lt (-j).toNat (show 0<period 0+1 by decide)
  omega

def go (k : Nat) := initial (prepare 0 k Sink.west) false (fun _ => false)
def endless := initial (control 0) false (fun _ => false)

theorem common (k : Nat) (j : Int) (l : seam k≤j) :
    go k j=endless j := by
  rw [go,endless,initial,initial]
  split
  · exact steady k j l (by omega)
  rfl

theorem compare (k : Nat) (j : Int) (r : j<0) :
    run (go k) (64360*k) (j-↑k)=Sink.west j ∧
    run endless (64360*k) (j-↑k)=control 0 j := by
  have g := (ship (n:=0) (k:=k) (y:=Sink.west) (startup _ false (fun _ => false))).1 j r
  have h := (travel (n:=0) (startup _ false (fun _ => false)) k).1 j r
  rw [trip,view,show -(k:Int)+j=j-↑k by omega] at g h
  exact ⟨g,h⟩

theorem after (k : Nat) (j : Int) (l : seam k+offset<j) :
    go k j=endless j := by
  by_cases f : seam k≤j
  · exact common _ _ f
  apply TagRelay.Apex.Beacon.rewind (t:=64360*k) (a:=seam k+offset+1) (b:=seam k)
    (fun i e _ => common _ _ e) _ j (by omega) (by omega)
  intro i e d
  have a := compare k (i-seam k) (by omega)
  rw [show i-seam k-↑k=i+↑(64360*k:Nat) by unfold seam;omega] at a
  rw [a.1,a.2,suffix _ (by omega) (by omega)]

theorem marked (k : Nat) : go k (seam k+offset)≠endless (seam k+offset) := by
  intro e
  have p := compare k offset range.2
  apply split
  rw [←p.1,←p.2]
  apply light_cone
  intro j l _
  have h : seam k+offset≤j := by unfold seam;omega
  rcases show seam k+offset=j ∨ seam k+offset<j by omega with f|f
  · subst j;exact e
  exact after _ _ f

theorem track (k : Nat) :
    prepare 0 k Sink.west (seam k+offset)≠control 0 (seam k+offset) := by
  have l : seam k+offset<0 := by unfold seam;have := range.2;omega
  simpa only [go,endless,initial,if_pos l] using marked k

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
