import Rule30.Quad.GliderTallyRead

/-! A count n is the number of further 46-tick waits to the marker.
At any wait, a literal bit detects whether the count is zero and
the two data cells record which branch was taken. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Stable)

structure Pending (x : Row) (j : Int) (n : Nat) (s : Stream) : Prop where
  bank : Bank x j 0 s
  quiet : Stable x j 44 (46*n)
  arrival : Mark (frame x (46*n)) j false

variable {x : Row} {j : Int} {s : Stream} {n t i : Nat} {a b : Bool}

theorem Pending.wait (h : Pending x j n s) (e : t ≤ 46*n) :
    Bank (frame x t) j t s := by
  have g := h.bank.wait (by decide) (t:=t) (fun i hi => h.quiet i (by omega))
  rwa [Nat.zero_add] at g

theorem Pending.ready (h : Pending x j n s) : Machine (frame x (46*n)) j false s :=
  ⟨h.arrival,(h.wait (Nat.le_refl _)).align (by rw [phase];simp)⟩

theorem Pending.skip (h : Pending x j n s) (e : i ≤ n) :
    Pending (frame x (46*i)) j (n-i) s := by
  refine ⟨(h.wait (t:=46*i) (by omega)).align (by omega),?_,?_⟩
  · intro k hk
    rw [←add]
    change Has _ _ _ (clock k)
    rw [clock_eq (s:=46*i+k) (by omega)]
    exact h.quiet _ (by omega)
  rw [←add,show 46*i+46*(n-i)=46*n by omega]
  exact h.arrival

theorem Pending.card (h : Pending x j n s) (p : s 0=.probe a b) :
    Stored x (j-2524) (.probe a b) false := by
  rw [←p]
  exact Bank.first (q:=false) h.bank

theorem Pending.arrive (h : Pending x j n s) (p : s 0=.probe a b) :
    Input (frame x (46*n)) (j-2524) a b := by
  apply Input.ofPair _ (by rw [Int.sub_add_cancel];exact h.arrival)
  rw [←p]
  exact h.ready.bank.first

theorem Pending.zero (h : Pending x j n s) (p : s 0=.probe a b) :
    frame x 2 (j-3)=(n==0) ∧ frame x 2 (j-2)=true := by
  rw [show j-3=j-2524+↑(2521:Nat) by omega,show j-2=j-2524+↑(2522:Nat) by omega]
  cases n with
  | zero =>
    have f := h.arrive p
    rw [Nat.mul_zero,origin] at f
    have z := after f 2 (m:=2523) (by change 2523+2*2≤2562;decide)
    exact ⟨(z 2521 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel),
      (z 2522 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel)⟩
  | succ n =>
    have g := (h.wait (t:=2) (by omega)) 0
    rw [p,show slot j 0=j-2524 by unfold slot;omega] at g
    exact ⟨(g 2521 (by decide)).symm.trans (by cases a <;> cases b <;> rfl),
      (g 2522 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel)⟩

theorem Pending.ink (h : Pending x j n s) (p : s 0=.probe a b) :
    Ink (frame x 1081) (j-2524) a b (n==0) := by
  by_cases e : n=0
  · have f := h.arrive p
    rw [e,Nat.mul_zero,origin] at f
    rw [e]
    exact f.fire
  rw [show (n==0)=false by simp [e]]
  by_cases g : 1081≤46*n
  · have f := (h.wait g) 0
    rw [p,show slot j 0=j-2524 by unfold slot;omega] at f
    exact Ink.fromBits f (by decide) (by cases a <;> cases b <;> decide +kernel)
  have f := (h.arrive p).idle ⟨23-n,by omega⟩
  dsimp only at f
  rwa [←add,show 46*n+(23+46*(23-n))=1081 by omega] at f

structure Visit (x : Row) (j : Int) (a b z : Bool) : Prop where
  original : x (j-1379)=a ∧ x (j-1380)=b
  zero : frame x 2 (j-3)=z ∧ frame x 2 (j-2)=true
  writes : Ink (frame x 1081) (j-2524) a b z
  reads : frame x 1082 (j-1381)=(a && (b ^^ z))

theorem Pending.visit (h : Pending x j n s) (p : s 0=.probe a b) (e : i ≤ n) :
    Visit (frame x (46*i)) j a b (i==n) := by
  have g := h.skip e
  have q := (g.card p).pair
  have z := g.ink p
  rw [show (i==n)=(n-i==0) by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];omega]
  refine ⟨?_,g.zero p,z,?_⟩
  · rw [show j-1379=j-2524+1145 by omega,show j-1380=j-2524+1144 by omega]
    simpa using q
  rw [show 1082=1081+1 by decide,add (frame x (46*i)),show j-1381=j-2524+1143 by omega]
  exact z.next

end Rule30.Quad.Glider.Tally
