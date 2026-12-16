import Rule30.DoubleRelayBobbinTrackPostCueStart

/-! A column-only receiver. Arm once at any tick in the listening
interval. On the first failure of the drift equation, wait 22,148
ticks for the raw bit. Further copies follow every 68,144 ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

def sample (x : Row) (t r : Nat) := run x (t+128720+22148+68144*r) (-884)

def Break (x : Row) (e s : Nat) :=
  e≤s ∧ ¬quiet x s ∧ ∀j,e≤j → j<s → quiet x j

def answer (x : Row) (e r : Nat) (b : Bool) := ∃s,Break x e s ∧ sample x s r=b

def Heard (x : Row) (k n : Nat) (v : Bool) :=
  First x (start k) ∧ ∀m≤n,sample x (start k) m=v

variable {x y : Row} {e t s k n r : Nat} {u b v : Bool}

theorem later (h : First x t) (p : e≤t) :
    Break x e s ↔ s=t := by
  constructor
  · intro w
    rcases (show s<t ∨ t<s ∨ s=t by omega) with a|a|a
    · exact False.elim (w.2.1 (h.1 _ a))
    · exact False.elim (h.2 (w.2.2 _ p a))
    exact a
  rintro rfl
  exact ⟨p,h.2,fun j _ l => h.1 j l⟩

theorem data (g : Sink.Launch x 0 b) (r : Nat) :
    run x (36669+68144*r) (-884)=b := by
  have z := Sink.atSensor g (2+4*r) 2115 (by decide)
  rw [show Sink.arrival 0+17036*(2+4*r)+2115=36669+68144*r by
    rw [show Sink.arrival 0=482 by rfl];omega] at z
  rw [show (-884:Int)=sensor from rfl,z,Fixed.tone]
  have c : Fixed.baseline 2115=false := by decide +kernel
  cases b <;> simp [c,Sink.hits,show (2+4*r)%4=2 by omega]

theorem receive (g : Mask.Pin (Post.source x k) (Mask.control k) u b) (l : 2≤k) (r : Nat) :
    sample x (start k) r=(u && b) := by
  have z := data (Mask.receipt g (by omega)) r
  rw [sample,ending l,show fly k+14521+22148+68144*r=64360*k+(36669+68144*r) by
    unfold fly;omega,run_add]
  exact z

theorem listen (g : Mask.Pin (Post.source x k) (Mask.control k) u b) (l : 2≤k) :
    Heard x k n (u && b) :=
  ⟨first g l,fun _ _ => receive g l _⟩

theorem answer_iff (h : Heard x k n b) (l : e≤start k) (m : r≤n) :
    answer x e r v ↔ b=v := by
  constructor
  · rintro ⟨s,p,q⟩
    rw [(later h.1 l).mp p,h.2 _ m] at q
    exact q
  intro f
  exact ⟨start k,(later h.1 l).mpr rfl,(h.2 r m).trans f⟩

theorem transport (g : Heard x k n v)
    (f : ∀j≤start k+128720+22148+68144*n,run x j (-884)=run y j (-884)) :
    Heard y k n v := by
  have a (j : Nat) (l : j≤start k) : quiet x j ↔ quiet y j := by
    rw [quiet,f _ (by omega),f j (by omega),f (j+64360) (by omega),
      f (j+128720) (by omega)]
    rfl
  refine ⟨⟨fun j l => (a j (by omega)).mp (g.1.1 _ l),
    fun p => g.1.2 ((a _ (Nat.le_refl _)).mpr p)⟩,?_⟩
  intro r l
  rw [sample,←f _ (by omega)]
  exact g.2 r l

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
