import Rule30.RecurrentAddresses

/-!
At each checkpoint the newest gate has its full left control
program. Every earlier address simultaneously presents its input,
and one tick later all these physical sites compute their NOTs.
-/
namespace Rule30.Recurrent.Line

structure Active (x : Row) (n : Nat) (f : Nat → Bool) (c : Bool) : Prop where
  blank : Blank x
  archive : ∀ i < n, read x (address i) = (true,false,f i)
  live : Live (fetch x n) c

def write (x : Row) (n : Nat) (e : Bool) : Row :=
  if e then toggle x (place n) else x

def next (x : Row) (n : Nat) (e : Bool) :=
  Ruler.frame (write x n e) (13*wait (epoch n))

theorem fresh (a b : Bool) (f : Nat → Bool) :
    Active (firstRow a b) 0 f (a && b) := by
  refine ⟨initial_blank _ _,fun i hi => False.elim (by omega),?_⟩
  have e : fetch (firstRow a b) 0 = firstRow a b := by funext i; simp [fetch,epoch]
  rw [e]
  exact initial_live _ _

variable {x : Row} {n : Nat} {f : Nat → Bool} {c : Bool}

theorem Active.command (h : Active x n f c) : read x (address n) = (true,false,c) := by
  rw [← read_fetch]
  exact h.live.inputs

theorem Active.current (h : Active x n f c) (e : Bool) :
    read (write x n e) (address n) = (true,false,c ^^ e) := by
  cases e
  · simpa only [write,if_neg (by decide : ¬false=true),Bool.xor_false] using h.command
  have q := h.command
  rw [read,Prod.mk.injEq,Prod.mk.injEq] at q
  rw [write,if_pos rfl]
  simp only [read,toggle,place,
    if_neg (show address n ≠ address n+2 by omega),
    if_neg (show address n+1 ≠ address n+2 by omega),q.1,q.2.1,q.2.2,Bool.xor_true,if_true]

theorem Active.earlier (h : Active x n f c) (e : Bool) (i : Nat) (hi : i < n) :
    read (write x n e) (address i) = (true,false,f i) := by
  rw [← h.archive i hi]
  cases e
  · rfl
  have lt := separate hi
  rw [write,if_pos rfl]
  simp only [read,toggle,if_neg (show address i ≠ place n by omega),
    if_neg (show address i+1 ≠ place n by omega),if_neg (show address i+2 ≠ place n by omega)]

theorem Active.step (h : Active x n f c) (e : Bool) (target : f n = (c ^^ e)) :
    Active (next x n e) (n+1) f (f n) := by
  have b : Blank (write x n e) := by
    cases e
    · exact h.blank
    · exact h.blank.edit n
  refine ⟨b.future _,?_,?_⟩
  · intro i hi
    rw [next,b.preserve n i (by omega)]
    by_cases eq : i = n
    · subst i; rw [h.current,target]
    · exact h.earlier e i (by omega)
  · rw [next,map_fetch,target]
    cases e
    · rw [write,if_neg (by decide : ¬false=true),Bool.xor_false,wait,
        show 32*2^(span (epoch n)) = 8*(4*2^(span (epoch n))) by omega]
      exact h.live.period _
    · rw [write,if_pos rfl,Bool.xor_true,edit_fetch,wait]
      have pos : 0 < 2^(span (epoch n)) := Nat.pow_pos (by decide)
      rw [show 2^(span (epoch n)) = (2^(span (epoch n))-1)+1 by omega]
      exact h.live.redirect _

theorem normal (a b : Bool) (n : Nat) :
    Active (snapshot (firstRow a b) n) n (fun _ => a && b) (a && b) := by
  induction n with
  | zero =>
    rw [snapshot,epoch,Nat.mul_zero,Ruler.origin]
    exact fresh _ _ _
  | succ n ih =>
    rw [next_snapshot]
    exact ih.step false (by simp)

theorem combined (a b : Bool) (n i : Nat) (hi : i ≤ n) :
    let y := snapshot (firstRow a b) n
    read y (address i) = (true,false,a && b) ∧
    Ruler.frame y 1 (address i) = !(a && b) := by
  have r : read (snapshot (firstRow a b) n) (address i) = (true,false,a && b) := by
    by_cases eq : i = n
    · subst i; exact (normal _ _ _).command
    · exact (normal a b n).archive i (by omega)
  exact ⟨r, (emit_fetch _ _).symm.trans (emitted _ _ ((read_fetch _ _).trans r))⟩

/-- Physical coordinates. The origin of the address system moves
one site to the right per tick. Allocation proceeds to its left. -/
def tick (n : Nat) := 419+13*epoch n
def location (n i : Nat) : Int := -121+13*(epoch n:Int)-19*(epoch i:Int)

theorem simultaneous (a b : Bool) (n i : Nat) (hi : i ≤ n) :
    read (run (source a b) (tick n)) (location n i) = (true,false,a && b) ∧
    run (source a b) (tick n+1) (location n i+1) = !(a && b) := by
  obtain ⟨left,right⟩ := combined a b n i hi
  simp only [read,snapshot,located,address] at left
  rw [snapshot,← Ruler.add,located,address] at right
  rw [← left,← right,read,tick,location]
  constructor
  · congr 3 <;> omega
  · congr 1 <;> omega

theorem different (n : Nat) {i j : Nat} (lt : i < j) : location n j+2 < location n i := by
  have h := separate lt
  unfold place address at h
  unfold location
  omega

end Rule30.Recurrent.Line
