import Rule30.QuickLibraryPulseDeckStep
import Rule30.QuickLibraryPulseProgram

/-!
The same prepared left half works for every valid register and
payload. The program clock and all data have an exact row invariant.
The register is the previously computed bit at site two.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck
open Packet
open Steer.Motor (Above)
open Watched.Control (Rail)

def Card.wind (c : Card) (p : Rail) : Nat → Rail
  | 0 => p
  | n+1 => pull (c.wind p n) (c.pair (103-n))

def Card.emit (c : Card) (p : Rail) : Rail := fun i =>
  if i<104 then c.code.testBit (103-i) else c.wind p 104 (i-104)

def Armed (x : Row) (c : Card) (w : Nat) := Above x (-104) (c.input w)

structure Ready (x : Row) (c : Card) (p : Rail) (b : Bool) (w : Nat) : Prop where
  register : Reg b w
  program : Left x 0 (c.emit p)
  data : Above x 0 w

variable {x : Row} {b : Bool} {c : Card} {p q : Rail} {w n m t : Nat}

theorem Ready.armed (h : Ready x c p b w) : Armed x c w := by
  have instr : Has x (-104) 104 c.code := by
    intro k hk
    have e := h.program (103-k)
    rw [Card.emit,if_pos (by omega),show 103-(103-k)=k by omega,
      show (0:Int)-1-↑(103-k)= -104+↑k by omega] at e
    exact e.symm
  exact Above.prepend instr h.data

theorem Armed.atTime (h : Armed x c w) (t : Nat) :
    Above (run x t) (-104+↑t) (evolve (c.input w) t) := Above.after h t

theorem Ready.clock (h : Ready x c p b w) (le : t≤104) :
    Left (run x t) (-104+↑t) (c.wind p (104-t)) := by
  induction t with
  | zero =>
    intro i
    have e := h.program (i+104)
    rw [Card.emit,if_neg (by omega),Nat.add_sub_cancel,
      show (0:Int)-1-↑(i+104:Nat)= -104+↑(0:Nat)-1-↑i by omega] at e
    exact e
  | succ t ih =>
    have q := ih (by omega)
    rw [show 104-t=103-t+1 by omega,Card.wind,show 103-(103-t)=t by omega] at q
    have e := h.register.shield c (t:=t) (by omega)
    rw [←h.armed.atTime t 0,←h.armed.atTime t 1,Int.natCast_zero,Int.add_zero] at e
    rw [show 104-(t+1)=103-t by omega,
      show (-104:Int)+↑(t+1:Nat)= -104+↑t+1 by omega]
    exact q.next e

theorem Ready.execute (h : Ready x c p b w) :
    run x 104=seed p (c.next w) :=
  whole (h.clock (t:=104) (by decide)) (h.armed.atTime 104)

theorem Ready.control (h : Ready x c p b w) :
    x 2=b := (h.data 2).trans h.register.bit

theorem Ready.slot {l r : Bool} (h : Ready x (.slot l r) p b w) :
    run x 8 10=b ∧ run x 8 (-8)=l ∧ run x 8 (-10)=r ∧
    run x 11 2=select b l r := by
  obtain ⟨u,v,d⟩ := h.register.early l r
  exact ⟨(h.armed.atTime 8 106).trans u,(h.armed.atTime 8 88).trans v,
    (h.armed.atTime 8 86).trans d,(h.armed.atTime 11 95).trans (h.register.selected l r)⟩

theorem Ready.sample (h : Ready x .probe p b w) : run x 12 12=sense w :=
  h.armed.atTime 12 104

theorem Ready.display (h : Ready x c p b w) :
    Has (run x 26) (-78) 87 (c.header b (sense w)) := by
  intro i hi
  rw [←h.register.face c,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact (h.armed.atTime 26 i).symm

theorem Ready.inverts (h : Ready x c p b w) : run x 91 2=(!c.out b (sense w)) :=
  (h.armed.atTime 91 15).trans (h.register.inverts c)

theorem Ready.result (h : Ready x c p b w) : run x 104 2=c.out b (sense w) :=
  (h.armed.atTime 104 2).trans (h.register.next c).bit

def choose (x : Row) := select (x 7) (x 8) (x 6)

theorem Ready.clocked (h : Ready x c p b w) :
    Has (run x 26) (-78) 78 Deck.clock ∧
    choose (run x 26)=c.out b (sense w) ∧ run x 26 2=c.out b (sense w) := by
  have raw (i : Nat) (hi : i<9) :
      run x 26 ↑i=(c.face b (sense w)).testBit i := by
    have e := h.display (78+i) (by omega)
    rw [show (-78:Int)+↑(78+i:Nat)=↑i by omega] at e
    rw [←e]
    simpa [Plan.Packed.bit,Card.header,show 78+i-78=i by omega] using
      (Plan.Packed.join_right (L:=1) (x:=Deck.clock) (y:=c.face b (sense w))
        (j:=0) (i:=78+i) (n:=78) (by omega))
  refine ⟨?_,?_⟩
  · intro i hi
    rw [←h.display i (by omega)]
    symm
    simpa [Plan.Packed.bit,Card.header] using
      (Plan.Packed.join_left (L:=1) (x:=Deck.clock) (y:=c.face b (sense w)) (j:=0) (by decide) hi)
  change select (run x 26 ↑(7:Nat)) (run x 26 ↑(8:Nat)) (run x 26 ↑(6:Nat))=_ ∧
    run x 26 ↑(2:Nat)=_
  rw [raw 7 (by decide),raw 8 (by decide),raw 6 (by decide),raw 2 (by decide)]
  generalize sense w=d
  cases c with
  | probe => cases b <;> cases d <;> decide
  | slot l r => cases l <;> cases r <;> cases b <;> cases d <;> decide

theorem Ready.addressed {l r : Bool} (h : Ready x (.slot l r) p b w) :
    run x 26 7=b ∧ run x 26 8=l ∧ run x 26 6=r := by
  have e7 := h.display 85 (by decide)
  have e8 := h.display 86 (by decide)
  have e6 := h.display 84 (by decide)
  have tag (d : Bool) :
      let face := (Card.slot l r).header b d
      face.testBit 85=b ∧ face.testBit 86=l ∧ face.testBit 84=r := by
    cases b <;> cases l <;> cases r <;> cases d <;> decide
  obtain ⟨u,v,z⟩ := tag (sense w)
  exact ⟨e7.symm.trans u,e8.symm.trans v,e6.symm.trans z⟩

private theorem same_wind (h : Same p q n) (c : Card) (r : Nat) :
    Same (c.wind p r) (c.wind q r) n := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Card.wind,Card.wind];exact ih.pull _

theorem same_emit (h : Same p q n) (c : Card) :
    Same (c.emit p) (c.emit q) (104+n) := by
  intro j hj
  rw [Card.emit,Card.emit]
  split
  · rfl
  exact same_wind h _ _ _ (by omega)

abbrev Script := Nat → Card

def build (s : Script) (k : Nat) : Nat → Rail
  | 0 => fun _ => false
  | r+1 => (s k).emit (build s (k+1) r)

def tape (s : Script) (k i : Nat) := build s k (i+1) i
def start (s : Script) (w : Nat) := seed (tape s 0) w

def word (s : Script) (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => (s k).next (word s w k)

def control (s : Script) (w k : Nat) := (word s w k).testBit 2

private theorem converge (s : Script) (k : Nat) (le : n≤m) :
    Same (build s k n) (build s k m) (104*n) := by
  induction n generalizing k m with
  | zero => intro i hi;omega
  | succ n ih =>
    obtain ⟨a,rfl⟩ : ∃ a, m=a+1 := ⟨m-1,by omega⟩
    rw [build,build,show 104*(n+1)=104+104*n by omega]
    exact same_emit (ih _ (by omega)) _

private theorem agrees (s : Script) (k n : Nat) : Same (build s k n) (tape s k) (104*n) := by
  intro i hi
  have a := converge s k (n:=n) (m:=n+i+1) (by omega) i hi
  have b := converge s k (n:=i+1) (m:=n+i+1) (by omega) i (by omega)
  exact a.trans b.symm

theorem supply (s : Script) (k : Nat) : tape s k=(s k).emit (tape s (k+1)) := by
  funext i
  exact same_emit (agrees s (k+1) i) _ i (by omega)

theorem Reg.repeated (h : Reg b w) (s : Script) (k : Nat) :
    Reg (control s w k) (word s w k) := by
  induction k with
  | zero => rw [control,word,h.bit];exact h
  | succ k ih =>
    have a := ih.next (s k)
    rw [control,word,a.bit]
    exact a

theorem Reg.update (h : Reg b w) (s : Script) (k : Nat) :
    control s w (k+1)=(s k).out (control s w k) (sense (word s w k)) :=
  ((h.repeated s k).next (s k)).bit

theorem staged (s : Script) (k : Nat) (h : Reg b w) :
    Ready (seed (tape s k) w) (s k) (tape s (k+1)) b w :=
  ⟨h,by rw [supply s k];exact seed_left _ _,seed_data _ _⟩

theorem orbit (s : Script) (h : Reg b w) (k : Nat) :
    run (start s w) (104*k)=seed (tape s k) (word s w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih,word]
    exact (staged s k (h.repeated s k)).execute

theorem running (s : Script) (h : Reg b w) (k : Nat) :
    Ready (run (start s w) (104*k)) (s k) (tape s (k+1)) (control s w k) (word s w k) := by
  rw [orbit s h]
  exact staged s k (h.repeated s k)

theorem fixed (s : Script) (h : Reg b w) (k : Nat) :
    let x := start s w
    let t := 104*k
    Has (run x (t+26)) (-78) 78 Deck.clock ∧
    run x (t+26) 2=choose (run x (t+26)) ∧
    run x (t+91) 2=(!run x (t+26) 2) ∧ run x (t+104) 2=run x (t+26) 2 := by
  have ready := running s h k
  obtain ⟨clocked,u,v⟩ := ready.clocked
  simp only [run_add,u,v]
  exact ⟨clocked,True.intro,ready.inverts,ready.result⟩

end Rule30.Quick.Seven.Library.Pulse.Deck
