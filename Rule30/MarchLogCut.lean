import Rule30.MarchToggleLossless

namespace Rule30.MovingReel.March.Log
open Drive (Command)
open Echo (Agree cell route)
open Sand (Difference)
open ForwardLoom.Braid (view)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {x y p q : Row} {a b d : Bool} {m n i j k t : Nat}

/-! Exact transport of a first difference through a March compiler.
Counting from the adjacent western cell, a command adds 39 sites. -/

def Split (p q : Row) (k : Nat) := Agree p q k ∧ p (-1-k)≠q (-1-k)

theorem endpoint (s : Split p q k) (l : i≤k) :
    p (site i+13)=q (site i+13) ↔ i<k := by
  unfold site
  constructor
  · intro h
    by_cases g : i=k
    · subst i
      rw [show -14-(k:Int)+13= -1-k by omega] at h
      exact False.elim (s.2 h)
    omega
  intro h
  exact s.1 _ (by omega) (by omega)

theorem columns (c : Command) (s : Split p q k) (l : i+t≤k+26) (h : t≤26) :
    (Echo.cell c p i t=Echo.cell c q i t ↔ i+t<k+26) ∧
    (t<26 → (Echo.pair c p i).2.testBit t=(Echo.pair c q i).2.testBit t) := by
  induction i generalizing t with
  | zero =>
    by_cases v : t<26
    · rw [Echo.cell,Echo.cell,if_pos v,if_pos v]
      exact ⟨⟨fun _=>by omega,fun _=>rfl⟩,fun _=>rfl⟩
    rw [Echo.cell,Echo.cell,if_neg v,if_neg v,endpoint s (by omega)]
    exact ⟨by omega,fun r=>False.elim (v r)⟩
  | succ i ih =>
    by_cases v : t<26
    · have u := ih (t:=t) (by omega) h
      have r := ih (t:=t+1) (by omega) (by omega)
      have b := u.1.mpr (by omega)
      constructor
      · rw [Echo.past _ _ _ v,Echo.past _ _ _ v,b,u.2 v]
        rw [show i+1+t=i+(t+1) by omega,←r.1]
        exact (by decide : ∀x y z : Bool,((x ^^ y)=(x ^^ z) ↔ y=z)) _ _ _
      intro _
      rw [Echo.back,Echo.back]
      rw [Echo.cell,Echo.cell,if_pos v,if_pos v] at b
      exact b
    rw [Echo.cell,Echo.cell,if_neg v,if_neg v,endpoint s (by omega)]
    exact ⟨by omega,fun r=>False.elim (v r)⟩

theorem front (c : Command) (r : Int) (l : r< -13) :
    Echo.field c p r=Echo.cell c p (-14-r).toNat 0 := by
  rw [Echo.field,if_neg (by omega),Echo.cell,if_pos (by decide)]

theorem Split.cons (s : Split p q k) (c : Command) :
    Split (Echo.field c p) (Echo.field c q) (k+39) := by
  constructor
  · intro r l _
    by_cases g : r< -13
    · rw [front _ _ g,front _ _ g]
      exact (columns c s (by omega) (by decide)).1.mpr (by omega)
    rw [Echo.field,Echo.field,if_pos (by omega),if_pos (by omega)]
  intro u
  rw [front _ _ (by omega),front _ _ (by omega)] at u
  have r := (columns c s (i:=(-14-(-1-(↑(k+39:Nat):Int))).toNat)
    (t:=0) (by omega) (by decide)).1.mp u
  omega

theorem Split.many (s : Split p q k) (cs : List Command) :
    Split (route cs p) (route cs q) (k+39*cs.length) := by
  induction cs with
  | nil => simpa [route] using s
  | cons c cs ih =>
    rw [List.length_cons,show k+39*(cs.length+1)=k+39*cs.length+39 by omega]
    exact ih.cons c

end Rule30.MovingReel.March.Log
