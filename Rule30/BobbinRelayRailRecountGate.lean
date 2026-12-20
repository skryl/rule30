import Rule30.BobbinRelayRailRecountTable

/-!
The zero dispatcher can write a fresh counter on the same rail.
One instruction computes NOR of the old positivity bit and a fresh
operand. Its two controls are raw cells of one and the same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
open RingScan Carry Shadow.Control
set_option Elab.async false

def elbow (s : Tape) := Rec.concat (0xe : Nat).testBit 6 (Rec.concat wave28 28 s)
def gate (b : Bool) (s : Tape) := input (packed b (elbow s))
def nor (p b : Bool) := (!(p || b)).toNat

variable {x s : Tape} {n k : Nat} {p b : Bool} {a : State}

theorem elbowTable (a : State) (b : Bool) (i : Nat) (hi : i<42) :
    extended b a i=Rec.concat (register b a) 36 (0xe : Nat).testBit i := by
  have e (a : State) (b : Bool) (i : Fin 42) :
      extended b a i.val=Rec.concat (register b a) 36 (0xe : Nat).testBit i.val := by
    decide +revert +kernel
  exact e a b ⟨i,hi⟩

theorem extend (h : Window x n 36 (register b a)) (e : drop x (n+36)=elbow s) :
    Window x n 42 (extended b a) ∧ drop x (n+42)=Rec.concat wave28 28 s := by
  constructor
  · intro i hi
    rw [elbowTable _ _ _ hi,Rec.concat]
    split
    · exact h _ (by assumption)
    rw [show n+i=n+36+(i-36) by omega]
    exact (congrFun e (i-36)).trans (if_pos (by omega : i-36<6))
  rw [show n+42=n+36+6 by omega,Rec.split,e,elbow,Rec.tail]

theorem convert (h : Window x n 36 (register b a)) (e : drop x (n+36)=elbow s)
    (ha : a≠0) :
    Ready x (n+70) (if a=1 then 1 else 0) s := by
  obtain ⟨t,r⟩ := extend h e
  by_cases l : a=1
  · subst a;rw [if_pos rfl]
    exact append (n:=n+42) ⟨highCase t,r⟩
  rw [if_neg l]
  have w : Window x (n+42) 28 wave28 := fun i hi => (congrFun r i).trans (if_pos hi)
  exact ⟨markFromHot w (lowCase t ha l),
    by rw [show n+70=n+42+28 by omega,Rec.split,r,Rec.tail]⟩

theorem write (h : Contact.Ready x n (label p) (packed b (elbow s))) :
    Ready (passes x 3) (n+70) (nor p b) s := by
  have eq (i : Nat) (l : i<36) : drop x n i=mask b i := (congrFun h.tail i).trans (if_pos l)
  have raw (i : Nat) (l : i<36) : drop (passes x 3) n i=register b (act b (label p)) i := by
    rw [Rail.read,h.active,Rail.compare eq _ l,Rail.output _ _ _ l]
  have e : drop (passes x 3) (n+36)=elbow s := by
    apply unload (q:=boundary)
    · rw [stream,Rail.agree eq,h.active,terminal]
    rw [Rec.split,h.tail,packed,Rec.tail]
  have a (p b : Bool) :
      act b (label p)≠0 ∧ (if act b (label p)=1 then 1 else 0)=nor p b := by
    decide +revert +kernel
  rw [←(a p b).2]
  exact convert (n:=n) raw e (a p b).1

theorem execute (h : Ready x n k (gate b s)) :
    Ready (passes x 11) (n+85) (nor (positive k) b) s :=
  write (n:=n+15) (ordinary h)

theorem controls (h : Ready x n k (gate b s)) :
    passes x 8 (n+4)=positive k ∧ passes x 8 (n+17)=b :=
  ⟨contact h,(congrFun (ordinary h).tail 2).trans (Rail.literal b)⟩

theorem override (h : Ready x n k (gate b s)) (v : Bool) :
    Ready (passes (replace (passes x 8) (n+4) v) 3) (n+85) (nor v b) s :=
  write (n:=n+15) (forced h v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
