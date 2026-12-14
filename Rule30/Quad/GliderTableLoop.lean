import Rule30.Quad.GliderTableEdit

/-!
An unbounded alternating sequence of lookups and transmissions.
A default lookup has entries 1,0. In the same coordinates at each
launch, arbitrary replacements of the *two data cells only* are
allowed in the dependency test. Only the selected one is delivered.
-/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below)

def alternating (i : Nat) := decide (i%2=0)

structure Loop (x : Row) (j : Int) (q : Bool) : Prop where
  port : Port x j q
  tape : Tape x j 0 alternating

structure Ready (x : Row) (j : Int) (q a b : Bool) : Prop where
  port : Port x j q
  data : Stored x (j-2753) a b
  more : Tape x (j-2753) 2 (skip alternating 1)

structure Relay (x : Row) (j : Int) (q : Bool) : Prop where
  port : Port x j q
  tape : Tape x j 0 (skip alternating 1)

variable {x y : Row} {j : Int} {a b q v : Bool}

theorem twice : skip (skip alternating 1) 1=alternating := by
  funext i
  rw [skip,skip,alternating,alternating]
  rw [show (1+(1+i))%2=i%2 by omega]

theorem Loop.ready (h : Loop x j q) : Ready x j q true false := by
  refine ⟨h.port,?_,h.tape.rest⟩
  exact h.tape.head.replace (Nat.le_refl _) (by decide +kernel)

theorem Ready.load (h : Ready x j q a b) (c d : Bool) :
    Ready (put x (j-2753) c d) j q c d := by
  refine ⟨?_,h.data.load c d,h.more.keep ?_⟩
  · have a : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
    simpa only [Int.sub_add_cancel] using a.keep c d
  intro i hi
  exact (putBits ..).2.2 _ (by omega) (by omega)

theorem Ready.exec (h : Ready x j q a b) : Relay (frame x 2114) (j-2753) (pick a b q) := by
  have f : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
  obtain ⟨e,r⟩ := cross h.data f
  exact ⟨r,(h.more.wait e).align (by decide)⟩

theorem Ready.write (h : Ready x j q a b) :
    x (j+5)=q ∧ x (j-65)=a ∧ x (j-18)=b ∧ x (j-2748)=true ∧
      frame x 2114 (j-2748)=pick (x (j-65)) (x (j-18)) (x (j+5)) := by
  obtain ⟨l,r,start⟩ := h.data.bits
  have done := h.exec.port.bit
  rw [show j-2753+2688=j-65 by omega] at l
  rw [show j-2753+2735=j-18 by omega] at r
  rw [show j-2753+5=j-2748 by omega] at start done
  exact ⟨h.port.bit,l,r,start,by rw [h.port.bit,l,r,done]⟩

theorem Relay.advance (t : Tape x j 0 (skip alternating 1)) (p : Signal x j q v) :
    Loop (frame x 2114) (j-2753) v := by
  have a : Has x (j-2753) 2753 track := t.head
  have f : Signal x (j-2753+2753) q v := by rw [Int.sub_add_cancel];exact p
  obtain ⟨e,r⟩ := carryOn a f
  have b := t.rest.wait e
  rw [twice] at b
  exact ⟨r,b.align (by decide)⟩

theorem Relay.pass (h : Relay x j q) : Loop (frame x 2114) (j-2753) q :=
  Relay.advance h.tape h.port.signal

/-- Diagnostic only. An intervention on the write redirects the
whole next lookup with every intervening tile unchanged. -/
theorem Relay.change (h : Relay x j q) (v : Bool) :
    Loop (frame (Courier.set x (j+5) v) 2114) (j-2753) v := by
  apply Relay.advance (q:=q) _ (h.port.replace v)
  exact h.tape.keep (by intro i hi;rw [Courier.set,if_neg (by omega)])

theorem Ready.returned (h : Ready x j q a b) :
    Loop (frame x 4228) (j-5506) (pick a b q) := by
  rw [show 4228=2114+2114 by decide,add,show j-5506=j-2753-2753 by omega]
  exact h.exec.pass

theorem Loop.step (h : Loop x j q) : Loop (frame x 4228) (j-5506) (!q) := by
  rw [show (!q)=pick true false q by cases q <;> decide]
  exact h.ready.returned

theorem Loop.forever (h : Loop x j q) (n : Nat) :
    Loop (frame x (4228*n)) (j-5506*↑n) (q ^^ decide (n%2=1)) := by
  induction n with
  | zero => simpa [origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,add,show j-5506*↑(n+1:Nat)=j-5506*↑n-5506 by omega]
    have e : (q ^^ decide ((n+1)%2=1))=(!(q ^^ decide (n%2=1))) := by
      by_cases a : n%2=1
      · rw [a,show (n+1)%2=0 by omega]
        cases q <;> decide
      rw [show n%2=0 by omega,show (n+1)%2=1 by omega]
      cases q <;> decide
    rw [e]
    exact ih.step

end Rule30.Quad.Glider.Table
