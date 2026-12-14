import Rule30.QuickLibraryCourierProgram

/-!
On one ordinary trajectory every sufficiently deep address receives
the operation repeatedly. On the gated branch the receiving address
alternately passes and blocks the transmitted value. For a separate
programming experiment one can prescribe three consecutive receiver
bits while retaining the same schedule and launch.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def cell (x : Row) (r : Int) (n u m : Nat) := moving x (m*periodAt n+u) r

structure Receiver (x : Row) (j r : Int) (i l b : Bool) (n t : Nat) (s : Keys) : Prop where
  program : Program x j r i l b
  station : Station x r n t s
  soon : flight j r (command i l)+1<2*periodAt n

variable {x y : Row} {j r : Int} {i l b : Bool} {n t : Nat} {s : Keys}

theorem recurring (g : Flip x (periodAt n) r) (u m : Nat) :
    cell x r n u (m+1)=(!cell x r n u m) := by
  rw [cell,cell,show (m+1)*periodAt n+u=periodAt n+(m*periodAt n+u) by
    rw [Nat.succ_mul]; omega,g.inverts]

theorem Receiver.again (g : Receiver x j r i l b n t s) (m : Nat) :
    Program (moving x (m*periodAt n)) j r i l b := by
  refine ⟨g.program.1,g.program.2.1,fun v hv => ?_⟩
  have a := g.station.front.returns 0 m v hv
  rw [Nat.add_zero,moving_zero] at a
  exact a.trans (g.program.2.2 v hv)

theorem Receiver.visit (g : Receiver x j r i l b n t s) (m : Nat) :
    let q := command i l
    let x' := moving x (m*periodAt n)
    let u := flight j r q
    Transfer x' (Seal.edit x' (j+8)) r u (residue j r)
      (turn q (hops j r)) (carry q b (hops j r)) ∧
    cell x r n u (m+1)=(!cell x r n u m) ∧
    cell x r n (u+1) (m+1)=(!cell x r n (u+1) m) :=
  ⟨(g.again m).compare,recurring g.station.front _ _,recurring g.station.front _ _⟩

theorem Receiver.issue (g : Receiver x j r i l b n t s) (m : Nat) :
    let q := command i l
    Issued x r (m*periodAt n+flight j r q) (residue j r)
      (turn q (hops j r)) (carry q b (hops j r)) := by
  dsimp only [Issued]
  rw [moving_add]
  exact (g.again m).compare.issued

theorem Receiver.copy (g : Receiver x j r i l b n t s) (e : Upper r y x) :
    Receiver y j r i l b n t s := by
  have f := g.station.front
  have high (u : Nat) : Upper r (moving y u) (moving x u) := above e u
  have flip : Flip y (periodAt n) r := by
    refine ⟨?_,fun k hk => (e k hk).trans ((f.2 k hk).trans ((high _ _ hk).symm))⟩
    have h : (moving y (periodAt n) r ^^ moving x (periodAt n) r) = (y r ^^ x r) := by
      suffices a : ∀ u, (moving y u r ^^ moving x u r)=(y r ^^ x r) from a _
      intro u
      induction u with
      | zero => simp
      | succ u ih =>
        rw [moving_step,moving_step,high u (r+1) (by omega),high u (r+2) (by omega),←ih]
        have xor (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide +revert
        exact xor _ _ _
    have a := f.inverts 0
    rw [Nat.add_zero,moving_zero] at a
    rw [a] at h
    cases yf : moving y (periodAt n) r <;> cases xf : x r <;> cases yo : y r <;>
      simp [yf,xf,yo] at h ⊢
  have a := g.station
  refine ⟨⟨g.program.1,g.program.2.1,fun k hk => (e k hk).trans (g.program.2.2 k hk)⟩,
    ⟨a.early,a.deep,a.origin,a.quiet.copy (high _),flip,?_⟩,g.soon⟩
  exact fun z h => a.law z (fun k hk => (h k hk).trans (high _ k hk))

def configure (x : Row) (r : Int) (u : Nat) (d : Bits) (tail : Row) :=
  Seal.put x r (Seal.prepare x r u d) tail

theorem Receiver.load (g : Receiver x j r i l b n t s) (d : Bits) (tail : Row) :
    let u := flight j r (command i l)
    let y := configure x r u d tail
    Receiver y j r i l b n t s ∧ Seal.read (moving y u) r=d ∧
    (∀ v<r-2, y v=tail v) ∧
    Seal.read (moving (Seal.edit y (j+8)) u) r=d := by
  intro u y
  have eq : Upper r y x := putUpper _ _ _ _
  have v := g.copy eq
  have a : Seal.read (moving y u) r=d := Seal.prepared eq _ _ (putRead _ _ _ _)
  have h := v.program.compare.preserved u (Nat.le_refl _)
  refine ⟨v,a,fun i hi => ?_,?_⟩
  · simp only [y,configure,Seal.put,if_neg (show ¬r<i by omega),if_neg (show ¬r=i by omega),
      if_neg (show ¬r-1=i by omega),if_neg (show ¬r-2=i by omega)]
  rw [←a,Seal.read,Seal.read,←h _ (by omega),←h _ (by omega),←h _ (by omega)]

theorem bank (a : Seal.phase 0 j=64) (i l b : Bool) (n : Nat) (deep : 820≤n) :
    ∃ r≤j+9-↑n, ∃ t s, Receiver (seed j i l b) j r i l b n t s := by
  obtain ⟨r,hi,lo,t,s,g⟩ := (patch a i l b).install (n:=n) (by omega) (by omega)
  have f := delay_lt (residue j r) (turn (command i l) (hops j r))
  have lt := spacing g
  refine ⟨r,hi,t,s,⟨a,by omega,fun _ _ => rfl⟩,g,?_⟩
  unfold flight arrival
  unfold hops at *
  omega

end Rule30.Quick.Seven.Library.Courier
