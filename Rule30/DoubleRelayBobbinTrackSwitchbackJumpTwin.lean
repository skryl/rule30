import Rule30.DoubleRelayBobbinTrackSwitchbackJumpScene

/-! A distant second source independently runs its six commands and
writes another singleton. Both source patches preserve the first
delivery, even on the trials toggling the second generated head. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}


namespace Circuit
open Rotor.Front.Pair.Compass Queue.Flare Penta
variable {w : Program} {p a : Bool}

open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
variable {d : Int} {q c e : Bool}

def twin (w : Program) (d : Int) (p a b q c e : Bool) : Row := fun i =>
  if i<d+8 then board w p a b i else board w q c e (i-d)

def Agrees (x y : Row) := ∀i≤(6878:Int),x i=y i

theorem twinWest (w : Program) (p a b q c e : Bool) (l : 6871≤d) :
    Agrees (twin w d p a b q c e) (board w p a b) :=
  fun _ _=>if_pos (by omega)

theorem both (w : Program) (p a b q c e : Bool) (l : 6871≤d) :
    let x := twin w d p a b q c e
    Source x p a b ∧ Source (view x d) q c e := by
  intro x
  constructor
  · intro i u v
    exact (twinWest w p a b q c e l _ (by omega)).trans (source w p a b i u v)
  intro i u v
  dsimp only [x,view,twin]
  rw [if_neg (by omega),show d+i-d=i by omega]
  exact source w q c e i u v

theorem simultaneous (w : Program) (p a b q c e : Bool) (l : 6871≤d) :
    let x := twin w d p a b q c e
    run x 1312 1329=Logic.output p a b ∧
    run x 1312 (d+1329)=Logic.output q c e := by
  have u := both w p a b q c e l
  have v := u.2.generated.2
  rw [Fir.view_run,view] at v
  exact ⟨u.1.generated.2,v⟩

def switch (x : Row) (d : Int) (s r : Bool) : Row := fun i =>
  if (s=true ∧ i=1329) ∨ (r=true ∧ i=d+1329)
  then !run x 1312 i else run x 1312 i

def result (x : Row) (d : Int) (s r : Bool) :=
  Tide.frameAt (run (switch x d s r) 5560) true

theorem file (x : Row) (d : Int) :
    result x d false false=Tide.frameAt (run x 6872) true := by
  have e : switch x d false false=run x 1312 := by
    funext i;rw [switch,if_neg (by simp)]
  rw [result,e,←run_add]

theorem Agrees.transfer (h : Agrees x y) (l : 6871≤d) (s r : Bool) (i : Int) (u : i≤site true) :
    result x d s r i=
      (if s then Tide.frameAt (run (veto y 1312 1329) 5560) true
       else Tide.frameAt (run y 6872) true) i := by
  have t (z : Int) (f : z≤5566) : run x 1312 z=run y 1312 z := by
    apply light_cone
    intro k _ p
    exact h _ (by omega)
  cases s
  · rw [result,Tide.frameAt,view,if_neg (by decide),Tide.frameAt,view,
      show 6872=1312+5560 by decide,run_add]
    apply light_cone
    intro z a b
    simp [switch,show z≠d+1329 by omega,t z (by omega)]
  rw [result,Tide.frameAt,view,if_pos rfl,Tide.frameAt,view]
  apply light_cone
  intro z a b
  rw [switch,veto,t z (by omega)]
  simp [show z≠d+1329 by omega]

theorem receive {g : Bool → Bool → Bool} (h : Agrees x (board (dispatch g) p a b))
    (l : 6871≤d) (s r : Bool) :
    Admit g (result x d s r) (signal p a b ^^ s) := by
  obtain ⟨u,v⟩ := choose g p a b
  have f := h.transfer l s r
  cases s with
  | false =>
    simp only [Bool.xor_false,Bool.false_eq_true,if_false] at f ⊢
    exact enter (fresh u.1 (fun i l=>f _ (Int.le_of_lt l))) ((f _ (Int.le_refl _)).trans u.2.1)
  | true =>
    simp only [Bool.xor_true,if_true] at f ⊢
    exact enter (fresh v.1 (fun i l=>f _ (Int.le_of_lt l))) ((f _ (Int.le_refl _)).trans v.2.1)

theorem two (g : Bool → Bool → Bool) (p a b q c e : Bool) (l : 6871≤d) (s r : Bool) :
    let x := twin (dispatch g) d p a b q c e
    let y := result x d s r
    let first := signal p a b ^^ s
    Source x p a b ∧ Source (view x d) q c e ∧ Admit g y first ∧
      Emit g first (freshAt y first) (run y (interval true first)) := by
  have u := both (dispatch g) p a b q c e l
  have f := receive (twinWest (dispatch g) p a b q c e l) l s r
  exact ⟨u.1,u.2,f,f.ordinary⟩

end Circuit
end Rule30.TrackChime.Switchback.Fork.Jump
