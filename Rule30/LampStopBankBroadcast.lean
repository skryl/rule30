import Rule30.LampStopBankProbe

/-!
On a broadcast input the low register chooses which output list
each symbol contributes. Both branches use the same installed
second strip. Test the generated value by changing one cell after
the first strip, then reading the full new pair and stationary
detector on that separate path. No source result is preloaded.
-/
namespace Rule30.LampStop.Bank
open TrackSpool
open TrackSpool.Quad (Q)
open DoubleRelay.Bobbin Track
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {α : Type} (c : Controller α) {w : List α}

def response (w : List α) (p : Bool) : Q :=
  ⟨p,Duo.carry c false (mark true (w.flatMap (c.output p)))⟩

def pin (l : Nat) := site (2*l) l
def given (x : Row) (l : Nat) := run x (tick l) (pin l)
def edited (x : Row) (l : Nat) := trial x (2*l) l l
def endPair (y : Nat → Row) (l : Nat) := observed y (2*l) (2*l) 0

theorem select (e : Ready c w) (d : Track.kind c w=.broadcast) :
    scan zero (first c w)=⟨w.any c.flag,false⟩ := by
  have z := Track.initial (w:=w) e.1
  rw [initial c z e,Duo.broadcast z (fun y u => (e.2.1 y u).trans d) (e.2.2.2 d),d]
  rfl

theorem markJoin {u : List α} (h : u≠[]) (v : List α) (b : Bool) :
    mark b (u++v)=mark b u++mark false v := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  cases v <;> simp [mark]

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem follow (h : ∀x∈w,c.kind x=.broadcast) (p b r : Bool) :
    scan ⟨p,r⟩ ((mark b w).map (reply c))=
      ⟨p,Duo.carry c r (mark b (w.flatMap (c.output p)))⟩ := by
  induction w generalizing r b with
  | nil => rfl
  | cons x w ih =>
    have d := h x List.mem_cons_self
    have g := ne x p (by rw [d];decide)
    rw [markHead,List.map_cons,scan,List.flatMap_cons,markJoin g,Duo.carryAppend]
    simp only [reply,argument,Duo.advance,d,decide_not,decide_true,Bool.not_true,Bool.false_and,
      Bool.xor_false]
    rw [ih (fun y t => h y (List.mem_cons_of_mem _ t)),←Duo.carryXor]

theorem openCause {x : Row} (e : Ready c w) (d : Track.kind c w=.broadcast)
    (h : ∀i<seam w.length,x i=code c w i) :
    let l := w.length
    let p := given x l
    p=w.any c.flag ∧ run x (tick l) (pin l+1)=true ∧
    (∀ i,edited x l (tick l) i≠run x (tick l) i ↔ i=pin l) ∧
    endPair (run x) l=response c w p ∧
    endPair (edited x l) l=response c w (!p) ∧
    (∀t,detector.fires (run x t) ↔ t=date (2*l) ∧ testHead c w (response c w p)=true) ∧
    (∀t,detector.fires (edited x l t) ↔ t=date (2*l) ∧ testHead c w (response c w (!p))=true) := by
  have y : ∀i<cut (first c w++second c w).length,
      x i=board zero (first c w++second c w) (testHead c w) i := by
    rw [←both,short];exact h
  have m : (second c w)≠[] := List.ne_nil_of_length_pos
    (by rw [secondSize];exact List.length_pos_iff.mpr e.1)
  have a := gate zero (first c w) (second c w) (testHead c w) y
  have b := reread zero (first c w) (second c w) (testHead c w) y m
  have k := openFires zero (first c w++second c w) (testHead c w) y
  have r := openRead (x:=x) zero (first c w++second c w) [] (testHead c w)
    (by rw [List.append_nil];exact y)
  have s (p : Bool) : scan ⟨p,false⟩ (second c w)=response c w p :=
    follow c ne (fun z t => (e.2.1 z t).trans d) p true false
  have z : (first c w++second c w).length=2*w.length := short c w
  dsimp only at a b
  rw [z,firstSize,secondSize,select c e d,show swapped ⟨w.any c.flag,false⟩=
    ⟨!(w.any c.flag),false⟩ from rfl,s] at a b
  rw [List.append_nil,z,List.length_nil,join,select c e d,s] at r
  simp only [z,join,select c e d,s] at k
  dsimp only [given,pin]
  rw [a.1]
  exact ⟨rfl,a.2.1,only _ _ _ _,r,b,k,a.2.2⟩

theorem cause (e : Ready c w) (d : Track.kind c w=.broadcast) :
    let x := code c w
    let l := w.length
    let p := given x l
    p=w.any c.flag ∧
    endPair (run x) l=response c w p ∧
    endPair (edited x l) l=response c w (!p) ∧
    (∀t,detector.fires (run x t) ↔ t=date (2*l) ∧ testHead c w (response c w p)=true) ∧
    (∀t,detector.fires (edited x l t) ↔ t=date (2*l) ∧ testHead c w (response c w (!p))=true) := by
  obtain ⟨a,_,_,b,u⟩ := openCause c ne (x:=code c w) e d (fun _ _ => rfl)
  exact ⟨a,b,u⟩

end Rule30.LampStop.Bank
