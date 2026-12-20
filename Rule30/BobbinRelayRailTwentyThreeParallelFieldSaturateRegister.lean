import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturatePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A second live register at the countdown boundary. Two bits store
a residue modulo four. A third bit stores independent data, complemented
at one residue. Every ordinary pulse decrements the residue and
preserves the encoded data. On underflow the rule changes and the
data are released directly on a single ray.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

abbrev Phase4 := Fin 4
def phase (q : Phase4) (j : Nat) : Phase4 := ⟨(q.val+3*j)%4,by omega⟩
def coded (q : Phase4) (b : Bool) := 2+4*q.val+16*(b ^^ (q.val==3)).toNat
def released (q : Phase4) (b : Bool) := 3+4*(q.val ^^^ 1)+16*(b ^^ (q.val==1)).toNat
def Word (s : Tape) (w : Nat) := ∀k<5,s k=w.testBit k
def Stores (s : Tape) (q : Phase4) (b : Bool) := Word s (coded q b)

variable {x s : Tape} {n i j : Nat} {q : Phase4} {c b : Bool}

theorem Stores.opened (h : Stores s q b) : Open s := by
  have g (q : Phase4) (b : Bool) :
      (coded q b).testBit 0=false ∧ (coded q b).testBit 1=true := by decide +revert +kernel
  exact ⟨(h 0 (by decide)).trans (g _ _).1,(h 1 (by decide)).trans (g _ _).2⟩

theorem Stores.rotate (h : Stores s q b) :
    Stores (fillTrace history s) (phase q 1) b := by
  intro k l
  rw [fillLocalMany h _ k l,Repeat.many_ok]
  have e (q : Phase4) (b : Bool) (r : Fin 5) :
      (Repeat.manyBits history (coded q b)).testBit r.val=
      (coded (phase q 1) b).testBit r.val := by decide +revert +kernel
  exact e q b ⟨k,l⟩

theorem Stores.turns (h : Stores s q b) (j : Nat) :
    Stores (fillTrace (stack j) s) (phase q j) b := by
  induction j with
  | zero =>
    rw [show phase q 0=q by apply Fin.ext;unfold phase;simp [Nat.mod_eq_of_lt q.isLt]]
    exact h
  | succ j ih =>
    have e : phase q (j+1)=phase (phase q j) 1 := by apply Fin.ext;unfold phase;dsimp only;omega
    rw [show stack (j+1)=history++stack j from rfl,fill_append,e]
    exact ih.rotate

theorem Stores.exit (h : Stores s q b) :
    Word (fillTrace ((under.take 12).reverse) s) (released q b) := by
  intro k l
  rw [fillLocalMany h _ k l,Repeat.many_ok]
  have e (q : Phase4) (b : Bool) (r : Fin 5) :
      (Repeat.manyBits ((under.take 12).reverse) (coded q b)).testBit r.val=
      (released q b).testBit r.val := by decide +revert +kernel
  exact e q b ⟨k,l⟩

theorem Level.exit (h : Level x n 0) (a : Stores (drop x n) q b) :
    Word (drop (steps x 12) n) (released q b) := by
  have f : Future x n under := h.mark.future
  have g := Live.split (x:=x) (n:=n) (u:=(under.take 12).reverse) (a:=under.drop 12)
    (by rw [List.reverse_reverse,List.take_append_drop];exact f)
  have e : trace (steps x 12) n 12=(under.take 12).reverse := g.1
  rw [Repeat.before,e]
  exact a.exit

theorem active (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (a : Stores s q b)
    (l : j≤i) :
    let y := steps x (204+12*j)
    Level y (n+292) (i-j) ∧ Stores (drop y (n+292)) (phase q j) b := by
  obtain ⟨p,e,_⟩ := visits hn h d a.opened l
  dsimp only
  rw [e]
  exact ⟨p,a.turns _⟩

theorem terminal (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (a : Stores s q b) :
    Word (drop (steps x (216+12*i)) (n+292)) (released (phase q i) b) := by
  obtain ⟨v,r⟩ := active hn h d a (Nat.le_refl _)
  rw [Nat.sub_self] at v
  rw [show 216+12*i=204+12*i+12 by omega,steps_add]
  exact v.exit r

theorem write (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (a : Stores s q b) :
    let t := 216+12*i
    Rule30.run (row x) t (↑t-↑(n+296:Nat))=(b ^^ ((phase q i).val==1)) := by
  have g (q : Phase4) (b : Bool) :
      (released q b).testBit 4=(b ^^ (q.val==1)) := by decide +revert +kernel
  change Machine.sample _ _ _=_
  rw [Machine.ordinary]
  exact (terminal hn h d a 4 (by decide)).trans (g _ _)

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
