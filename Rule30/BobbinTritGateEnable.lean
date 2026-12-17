import Rule30.BobbinTritGateSuppression

/-! An actual third input enables or suppresses a whole growing
gate. Disabled tapes replace P by Y and still survive. Both choices
belong to one family under the same stationary receiver. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

def idle (a b : Bool) (w : Tape) :=
  ((front a b).flatMap loader++(copies X 3++w.flatMap loader))++zeros 4

variable (a b : Bool) (w : Tape)

theorem fixed : (idle a b w).length=15*(3+w.length)+4 := by
  rw [idle,List.length_append,List.length_append,List.length_append,(prepare _).2,
    (prepare _).2,show (front a b).length=2 from rfl,show (copies X 3).length=15 from rfl,
    show (zeros 4).length=4 from rfl]
  omega

theorem idleStart :
    phase (idle a b w).length=4 ∧
    line source (idle a b w) (idle a b w).length=muted a b w 3 0 := by
  constructor
  · rw [fixed]
    apply Fin.ext
    change (15*(3+w.length)+4)%5=4
    omega
  have g := Fifo.produced (idle a b w) 0
  rw [Nat.zero_add] at g
  exact g.trans (Weft.pad (Weft.combine (prepare _).1
    (Weft.combine (x:=copies X 3) (y:=copies Y 3) ⟨rfl,rfl⟩ (prepare _).1)) _)

theorem sizes (n : Nat) :
    (muted a b (counterweight a b) 3 n).length+5*((n+1)/3)=width 3 n :=
  (shorterBy a b (counterweight a b) n).symm.trans (balanced _ _ _)

theorem survives (i : Nat) : line source (idle a b w) i ≠ [] := by
  have q := idleStart a b w
  have f := ongoing q.1 q.2 i
  have le : i≤after a b w 3 (idle a b w).length i := by
    clear f
    induction i with
    | zero => omega
    | succ i ih =>
      have h : 0<(muted a b w 3 i).length := by
        rw [muted,List.length_append,List.length_append,copies.length,
          show Y.length=5 from rfl];omega
      rw [after]
      omega
  intro z
  have g := Bobbin.blank _ i (after a b w 3 (idle a b w).length i-i) z
  rw [Nat.add_sub_of_le le,f.2] at g
  have h := congrArg List.length g
  rw [muted,List.length_append,List.length_append,copies.length,
    show Y.length=5 from rfl,List.length_nil] at h
  omega

def selection (a b on : Bool) := if on then raw (program a b) else idle a b (counterweight a b)

theorem control (on : Bool) :
    (selection a b on).length=15*9+4 ∧ ∀i,line source (selection a b on) i≠[] := by
  cases on
  · exact ⟨fixed _ _ _,survives _ _ _⟩
  exact ⟨rawSize _,Trit.ongoing (loaded _) (List.cons_ne_nil _ _)⟩

def enable (f : Word → Bool) : Port where
  accept := f
  code _ y := selection (selected y 0) (selected y 1) (selected y 2)
  size := 15*9+4
  width _ _ := (control _ _ _).1
  safe _ _ _ := (control _ _ _).2

variable (f : Word → Bool) (x : Word)

def key := start (enable f) x [a,b,true]
def off (n : Nat) := after a b (counterweight a b) 3 (key a b f x) n
def on (n : Nat) := time (key a b f x) (program a b) n

theorem disabled (e : f x=false) (n : Nat) :
    phase (off a b f x n)=4 ∧
      line source (Weft.seed (enable f).task x [a,b,false]) (off a b f x n)=
        muted a b (counterweight a b) 3 n := by
  have h := (enable f).tracks x [a,b,false] e (enable f).size (Nat.le_of_eq ((enable f).width _ _))
  let v := idle a b (counterweight a b)
  have u : (enable f).code x [a,b,false]=v := rfl
  have l : (enable f).size=v.length := by rw [←u,(enable f).width]
  have q := idleStart a b (counterweight a b)
  rw [u,l] at h
  exact ongoing (j:=key a b f x) (by
    change phase ((enable f).offset x [a,b,false]+(enable f).size)=4
    rw [l]
    exact h.1.trans q.1) (by
    change line source _ ((enable f).offset x [a,b,false]+(enable f).size)=_
    rw [l]
    exact h.2.trans q.2) _

theorem enabled (e : f x=false) (n : Nat) :
    phase (on a b f x n)=4 ∧
    line source (Weft.seed (enable f).task x [a,b,true]) (on a b f x n)=layer (program a b) n :=
  turn (initial (enable f) x [a,b,true] e (v:=program a b) rfl) _

theorem startSame : on a b f x 1=off a b f x 1 := by
  have h := shorterBy a b (counterweight a b) 0
  change (layer (program a b) 0).length=(muted a b (counterweight a b) 3 0).length+0 at h
  rw [on,off,time,after,h]
  rfl

end Rule30.ForwardLoom.Bobbin.Trit.Gate
