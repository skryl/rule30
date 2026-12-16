import Rule30.FlareTidepoolJoint

/-! A film keeps the complete history including all pre-edit
measurements. Later edits never replace earlier frames. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict witness splice)
set_option Elab.async false
variable {x y : Row} {a i j s : Int} {d t u n k m : Nat}

abbrev Film := Nat → Row

/-- Optional toggle of one physical site at a single date. -/
def adjust (x : Row) (u : Nat) (a : Int) (b : Bool) :=
  if b then veto x u a else run x u

def intervene (A : Film) (u : Nat) (a : Int) (b : Bool) : Film :=
  fun v => if v<u then A v else run (adjust (A u) 0 a b) (v-u)

def Free (A : Film) (t : Nat) := ∀u,A (t+u)=run (A t) u

theorem Free.initial (x : Row) : Free (Rule30.run x) 0 := by
  intro v
  rw [Nat.zero_add,Rule30.run]

variable {X Y : Film}

theorem beforeEdit (l : n<u) (A : Film) (a : Int) (b : Bool) :
    intervene A u a b n=A n := by rw [intervene,if_pos l]

theorem Free.edit (h : Free X t) (u k : Nat) (a : Int) (b : Bool) :
    intervene X (t+u) a b (t+u+k)=run (adjust (X t) u a b) k := by
  rw [intervene,if_neg (by omega),Nat.add_sub_cancel_left,h u]
  cases b <;> rfl

theorem Free.off (h : Free X t) (u : Nat) (a : Int) :
    intervene X (t+u) a false=X := by
  funext n
  by_cases q : n<t+u
  · exact beforeEdit q ..
  obtain ⟨k,rfl⟩ : ∃k,n=t+u+k := ⟨n-(t+u),by omega⟩
  rw [h.edit,adjust,if_neg (by decide),←run_add, Nat.add_assoc,h]

theorem restarted (X : Film) (t k : Nat) (a : Int) (b : Bool) :
    Free (intervene X t a b) (t+k) := by
  intro v
  rw [intervene,if_neg (by omega),intervene,if_neg (by omega),←run_add,
    Nat.add_sub_cancel_left, Nat.add_assoc,Nat.add_sub_cancel_left]

theorem Joint.adjusted (z : Joint x y s t) (g : Recovery t u k a) (b : Bool) :
    Joint (run (adjust x u a b) k) (run (adjust y u (a+s) b) k) s (t-(u+k)) := by
  cases b
  · rw [adjust,adjust,if_neg (by decide),if_neg (by decide),←run_add,←run_add]
    exact z.skip g
  exact z.edited g

/-- Reusable at every aligned restart time. The extra row `w` is a
proof witness. Installation and intervention operate on `X,Y` directly. -/
structure Link (X Y : Film) (d t : Nat) : Prop where
  early : t≤d
  source : Free X t
  mounted : Free Y t
  valid : Joint (X t) (Y t) (Pin.shift d 6) (d-t)
  agrees : ∃w : Row,(∀v,t≤v → Y v=run w v) ∧ (∀v,Y v 2=run w v 2)

namespace Link

theorem load (x : Row) (l : Opens d) :
    Link (run (input x)) (run (install d x)) d 0 :=
  ⟨Nat.zero_le _,Free.initial _,Free.initial _,Joint.load x l,install d x,
    fun _ _ => rfl,fun _ => rfl⟩

theorem aperture (h : Free Y t) (e : t≤d)
    (z : Joint (X t) (Y t) (Pin.shift d 6) (d-t)) : Pin.Port (Y d) (Pin.place d) := by
  have q := z.port
  rwa [←h,Nat.add_sub_of_le e,show 6+Pin.shift d 6=Pin.place d by unfold Pin.shift;omega] at q

theorem port (h : Link X Y d t) : Pin.Port (Y d) (Pin.place d) :=
  aperture h.mounted h.early h.valid

theorem read (h : Link X Y d t) : Y d (Pin.place d)=X d 6 := by
  have q := h.valid.read
  rwa [←h.mounted,←h.source,Nat.add_sub_of_le h.early,
    show 6+Pin.shift d 6=Pin.place d by unfold Pin.shift;omega] at q

theorem record (h : Link X Y d t) :
    Verdict (fun v => Y v 2) (X d 6) (Pin.due d) := by
  obtain ⟨w,z,r⟩ := h.agrees
  have q := h.port
  rw [z d h.early] at q
  rw [←h.read,z d h.early,show (fun v => Y v 2)=(fun v => run w v 2) from funext r]
  exact Pin.Passage.record q (Pin.ready d)

end Link
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
