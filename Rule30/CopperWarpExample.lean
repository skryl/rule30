import Rule30.CopperWarpResult

/-! Static delay and a complete input family. Zero exits immediately to halt. Nonzero starts unbounded growth of the other counter. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

namespace Assembly
variable (y : Assembly Q)

private theorem marks (w : List (Cell Q)) (d : Bool) (h : ∀x∈w,y.c.kind x=.localStep) :
    ((Track.mark d w).map (Track.width y.c y.a.B)).sum=w.length*(16*y.a.B) := by
  induction w generalizing d with
  | nil => simp [Track.mark]
  | cons x u ih =>
    have r := ih false (fun z m => h z (.tail _ m))
    rw [show Track.mark d (x::u)=.cell d x::Track.mark false u by cases u <;> rfl,
      List.map_cons,List.sum_cons,r,Track.width,h x (.head _),List.length_cons,Nat.succ_mul u.length]
    change 16*y.a.B+0+u.length*(16*y.a.B)=u.length*(16*y.a.B)+16*y.a.B
    omega

theorem static :
    y.initial.length=8*(y.n+(width y.k*(16*y.a.B)+18*y.a.B)) := by
  have f : Track.Ready y.c y.w := y.safe 0 (Weave.Counter.present _ _)
  have d := y.marks y.w true (fun x m => (f.2.1 x m).trans y.mode)
  have add (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  rw [initial,Weave.length,Track.Alphabet.input_length,List.map_append,add,d,w,
    Weave.Counter.encode,pack,Weave.Index.array_length]
  simp only [n,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Track.width]

theorem synchronous (z : Assembly Q) (a : y.a=z.a) (p : y.p=z.p) (k : y.k=z.k) :
    y.delay=z.delay := by
  unfold delay rate Seal.period Seal.order Seal.radius Seal.width
  rw [y.static,z.static]
  unfold table payload ix cap n c
  rw [a,p,k]

end Assembly

namespace Example
def program : Program (Fin 3) := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .incY 1 else .halt

def source (x y : Nat) : Two.Config (Fin 3) := ⟨0,x,y⟩

def rig (k x y : Nat) (u : x<width k) (v : y<width k) : Assembly (Fin 3) :=
  ⟨Weave.Counter.symbols 3,program,source x y,k,⟨u,v⟩,by
    change ¬Two.Instr.decX (1 : Fin 3) 2=.halt
    decide⟩

private theorem forever (x y n : Nat) :
    ¬Two.stopped program (iterateSource (Two.step program) ⟨1,x,y⟩ n) := by
  induction n generalizing y with
  | zero => change ¬Two.Instr.incY (1 : Fin 3)=.halt;decide
  | succ n ih => exact ih (y+1)

theorem complete (k x y : Nat) (u : x<width k) (v : y<width k) :
    let z := rig k x y u v
    (Weft.detects z.arm.row ↔ Halts CTS.next CTS.halted (CTS.initial z.table z.initial)) ∧
    (Weft.detects z.arm.row ↔ x=0) := by
  dsimp only
  have e : Two.step program (source x y)=if x=0 then ⟨2,x,y⟩ else ⟨1,x-1,y⟩ := rfl
  constructor
  · apply Assembly.definitive
    change ¬Two.stopped program (Two.step program (source x y)) → ¬Halts _ _ _
    rw [e]
    split
    · exact fun b => False.elim (b rfl)
    rintro h ⟨n,a⟩
    cases n with
    | zero => exact (rig k x y u v).active a
    | succ n =>
      change Two.stopped program (iterateSource (Two.step program) (Two.step program (source x y)) n) at a
      rw [e,if_neg (by assumption)] at a
      exact forever _ _ _ a
  rw [Assembly.exactHit]
  change Two.stopped program (Two.step program (source x y)) ↔ x=0
  rw [e]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by change ¬Two.Instr.incY (1 : Fin 3)=.halt;decide) (by assumption)

end Example

end Rule30.Copper.Warp
