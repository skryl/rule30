import Rule30.GridRevisitMajorityTreeReach

/-!
The same physical sites record every candidate leaf. Offset and age depend only on shape and candidate, and the orbit uses all entries before any answers are known.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

def origin (n f : Nat) : Int := 78*↑(n-f-1:Nat)
def layout (l : Program) (u : Input) (f : Nat) : Row :=
  HiddenTile.Fir.view (Script.row (ops l) (supply l u)) (origin l.length f)
def board (t : List Nat) (u : Input) := layout (compile t 0) u (lead t)
def moment (a d : Nat) := 201+168*a+12*d
def date (t path : List Nat) := moment (offset t path) (age t path)

theorem sample (h : Goes u r 0 k) (y : Program)
    (n : r.length=α+1+j) (e : 13*α=13*β+2*γ) (w : 2*γ≤k) :
    let g:=probe (layout (r++y) u β) (moment α γ) j
    g 0=decide (2*γ<k) ∧ g 4=decide (k<2*γ+2) := by
  have a := Script.read (ops y) (h.valid y).1 γ (by rw [(h.valid y).2];omega)
  have b := Script.endPair (ops y) (h.valid y).1 γ (by rw [(h.valid y).2];omega)
  rw [(h.valid y).2] at a b
  have t : moment α γ+168*j=Script.date (ops r).length+12*γ := by
    unfold moment Script.date; rw [opLength]; omega
  have z (i : Nat) : origin (r++y).length β+(↑i-78*↑j)=78*↑(ops y).length+12*↑γ+↑i := by
    unfold origin; rw [opLength,List.length_append];omega
  dsimp only [probe,layout]
  rw [show ops (r++y)=ops r++ops y by simp [ops],t,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    HiddenTile.Fir.view_run,HiddenTile.Fir.view,z,z]
  exact ⟨by simpa using a,b⟩

theorem Site.read (h : Site l u 0 n α k) (e : 13*α=13*β+2*γ) (w : γ≤k) :
    let g:=probe (layout l u β) (moment α γ)
    let b:=u n
    let a:=u (n+1)
    g 0 0=decide (2*γ<number k b) ∧ g 0 4=decide (number k b<2*γ+2) ∧
    g 1 0=decide (2*γ<number k (b || a)) ∧ g 1 4=decide (number k (b || a)<2*γ+2) ∧
    g 2 0=decide (2*γ<number k (b || a)+1) ∧ g 2 4=decide (number k (b || a)+1<2*γ+2) := by
  obtain ⟨p,q,i,rfl,hp,v,rfl⟩ := h
  have s := v.append (one u n _)
  have y := s.append (two u n _)
  have c := y.append (up u _)
  have z := sample (j:=0) s ([(join,.pin (n+1)),(Signed.add,.fixed true),(subtract,.fixed true)]++q)
    (by simp [hp]) e (by unfold number;omega)
  have g := sample (j:=1) y ([(Signed.add,.fixed true),(subtract,.fixed true)]++q)
    (by simp [hp]) e (by unfold number;omega)
  have a := sample (j:=2) c ([(subtract,.fixed true)]++q)
    (by simp [hp]) e (by unfold number;omega)
  simp only [entry,List.append_assoc,List.cons_append,List.nil_append] at z g a ⊢
  exact ⟨z.1,z.2,g.1,g.2,a⟩

theorem pass (h : Site l u 0 n α k) (e : 13*α=13*β+2*γ) (w : γ<k) :
    passive (layout l u β) (moment α γ) := by
  obtain ⟨x,g,t,r,f,b⟩ := h.read e (Nat.le_of_lt w)
  dsimp only [passive]
  rw [x,g,t,r,f,b]
  simp [number]
  omega

theorem receive (h : Site l u 0 n α γ) (e : 13*α=13*β+2*γ) :
    reply (layout l u β) (moment α γ) (u n) (u (n+1)) := by
  obtain ⟨x,g,t,r,f,b⟩ := h.read e (Nat.le_refl _)
  dsimp only [reply]
  rw [x,g,t,r,f,b]
  generalize u n=s, u (n+1)=z
  cases s <;> cases z <;> simp [number] <;> omega

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
