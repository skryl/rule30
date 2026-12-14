import Rule30.TransitWakeMachine

/-!
One static circuit captures a live right-going source bit, evaluates
the programmed Boolean gates and places the answer at an arbitrary
high address of the left-going register. An independent word fills
all lower addresses. The source continues unaltered. Both backgrounds
are fixed independently of all gate and register choices.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree background)
open Ruler (frame)
open Commands (Tail)
open Arithmetic (Tape)
open West (Common Admitted read load Supplies)
open West.Gates (Instruction result)

def site (i : Nat) := address seed i
def target (n i : Nat) (v : Tape) := goal seed (n+7) i v
def program (n i : Nat) (v : Tape) (w : List Instruction) :=
  entry (site i) w (target n i v)

def machine (x : Row) (d : Int) (n : Nat) (far : Bool)
    (i : Nat) (v : Tape) (w : List Instruction) :=
  load x d (site i) n far (program n i v w)

def stop (n : Nat) (w : List Instruction) := n+duration w

structure Written (z : Row) (n i : Nat) (v : Tape) (b : Bool) : Prop where
  lower : Agree (site i-1) z (target n i v)
  value : z (site i)=b

variable {x y z data : Row} {n i : Nat} {d : Int} {far b : Bool}
  {w : List Instruction} {v : Tape}

theorem room (hi : 14≤i) : 15≤site i := by
  unfold site
  have := seed.mark.low i
  omega

theorem program.tail (hi : 15≤site i) (v : Tape) (w : List Instruction) :
    Tail (program n i v w) (n+duration w) n := by
  apply entry.tail hi
  intro k _
  have q := (seed.mark.after (n+7+4*choose seed (n+7) i v)).left
  rw [Nat.zero_add,cycle] at q
  unfold target goal Commands.edge
  rw [q _ (by omega),
    show n+duration w=n+7+4*(4*w.length) by unfold duration;omega,cycle]

theorem layout (hi : 15≤site i) (x : Row) (d : Int) (n : Nat) (far : Bool)
    (v : Tape) (w : List Instruction) (y z : Row) :
    let cut := West.address (site i) n far
    let run := machine x d n far i v w
    (∀ j : Int, j≤-28*↑(n+duration w+n) → run y j=background j) ∧
      (∀ j, j<cut → run y j=run z j) ∧
      ∀ t, Supplies (frame (run y) t) cut (frame y t) d := by
  refine ⟨fun j l => ?_,fun _ l => by simp [machine,load,West.prepare,West.attach,l],
    fun t => (West.supplies _ _ _ _).after t⟩
  apply West.left (program.tail hi v w)
  · unfold West.address
    split <;> omega
  omega

theorem captured (h : Common x data d n) (ok : Admitted data d n far)
    (i : Nat) (v : Tape) (w : List Instruction) :
    let z := machine x d n far i v w data
    Written (ray z (stop n w)) n i v (result w (read data d n far)) := by
  obtain ⟨p,u⟩ := West.loading (r:=site i) (goal:=program n i v w) h ok (entry.zero ..)
  obtain ⟨a,b⟩ := execute (y:=target n i v) (w:=w) p
  rw [u] at b
  dsimp only [stop]
  rw [Carrier.add]
  exact ⟨a,b⟩

theorem Written.rail (h : Written z n i v b) : Rail z (clock i) (site i) :=
  (seed.mark.target (n+7) i v).load h.lower

theorem Written.mark (h : Written z n i v b) (hi : 15≤site i) :
    Mark z (n+7+4*choose seed (n+7) i v) :=
  by simpa only [Nat.zero_add] using
    (seed.mark.splice (n+7) i v (by change 1<site i;omega) h.lower).1

theorem Written.word (h : Written z n i v b) (k : Nat) (lt : k<i) :
    z (site k)=v k ∧ ∀ t, ray z t (site k)=ray (target n i v) t (site k) := by
  have g : site k<site i := seed.mark.lower lt
  exact ⟨(h.lower _ (by omega)).trans (seed.mark.loaded _ _ _ _ lt),
    fun t => h.lower.after _ _ (by omega)⟩

theorem Written.indices (h : Written z n i v b) (hi : 15≤site i) (k : Nat)
    (lo : k≤i) : address z k=site k := by
  have f := h.mark hi
  have p : site k≤site i := by
    rcases Nat.eq_or_lt_of_le lo with e|l
    · subst k;exact Int.le_refl _
    exact Int.le_of_lt (seed.mark.lower l)
  have g := seed.mark.late k _ (Nat.le_trans (wait.mono lo) (choose.late seed (n+7) i v))
  have r : Rail z (clock k) (site k) :=
    g.load (fun j l => h.lower j (by change j≤site k-1 at l;omega))
  exact (f.index (t:=0) (by rw [start];exact r)).symm

end Rule30.Transit.Wake
