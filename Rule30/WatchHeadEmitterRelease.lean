import Rule30.WatchHeadEmitterEdge

/-!
A program pulse and a five-ray lower signal have a common first
occurrence. The test is restarted at a recognized command. It
cannot influence the automaton. The lower program bit, in contrast,
actually changes the entire drive.
-/
namespace Rule30.HeadEmitter
open Ruler (frame add)
open HeadRom (Deck read)
open Packet (evolve)

/-- Low bit first on rays −10 through −6. -/
def five (x : Row) :=
  (x (-10)).toNat + 2*(x (-9)).toNat + 4*(x (-8)).toNat +
    8*(x (-7)).toNat + 16*(x (-6)).toNat

def phase (b : Bool) (w : Nat) : Bool :=
  if b then decide (w=3 ∨ w=18) else decide (w=0)

def ready (x : Row) := phase (read x 0) (five x)

def First (x : Row) (t : Nat) : Prop :=
  ready (frame x t)=true ∧ ∀ k<t,ready (frame x k)=false

def wait (b : Bool) := if b then 15 else 0
def select (x : Row) := frame x 1 (-1)

theorem fixed (c : Bool) (d : Deck) (s k : Nat) (a : k≤17)
    (j : Int) (lo : -10≤j) (hi : j≤0) :
    frame (live c d s) k j=(evolve (strip c) (1+k)).testBit (j+10).toNat := by
  rw [live,←add,lower _ _ _ _ hi,
    HeadRom.reduce (by decide : 0<32) (a:=-10) (reset c 32 (Or.inr rfl)) _ j lo,
    show (32*s+1+k)%32=1+k by omega,window c _ (by omega) _ lo hi]

def clock (c : Bool) (k : Nat) :=
  let x := evolve (strip c) (1+k)
  (x.testBit 0).toNat + 2*(x.testBit 1).toNat + 4*(x.testBit 2).toNat +
    8*(x.testBit 3).toNat + 16*(x.testBit 4).toNat

theorem lowerClock (c : Bool) (d : Deck) (s k : Nat) (h : k≤15) :
    five (frame (live c d s) k)=clock c k := by
  rw [five]
  have f := fixed c d s k (by omega)
  rw [f (-10) (by decide) (by decide),f (-9) (by decide) (by decide),
      f (-8) (by decide) (by decide),f (-7) (by decide) (by decide),f (-6) (by decide) (by decide)]
  rfl

theorem inside (c : Bool) (d : Deck) (s : Nat) (j : Int) (a : 479≤j) (b : Bool) :
    frame (live c d s) (wait b) j=HeadRom.live d s j := by
  rw [live,←add,upper _ _ _ j (by omega),HeadRom.live]
  cases b with
  | false => rfl
  | true =>
    change frame _ (32*s+1+15) _=_
    rw [Nat.add_comm,add,Ruler.same (HeadRom.bank d) _ _ a]

theorem program (c : Bool) (d : Deck) (s : Nat) (b : Bool) (i : Nat) :
    read (frame (live c d s) (wait b)) i=read (HeadRom.live d s) i := by
  rw [HeadRom.read,HeadRom.read,inside _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega),
    inside _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega)]

theorem measured (c : Bool) (d : Deck) (s i : Nat) :
    read (live c d s) i=read (HeadRom.live d s) i := by
  simpa only [show wait false=0 by rfl,Ruler.origin] using program c d s false i

theorem release (c : Bool) (d : Deck) (s : Nat) :
    First (live c d s) (wait (read (live c d s) 0)) := by
  let b := read (live c d s) 0
  have v : wait b≤15 := by cases b <;> decide
  refine ⟨?_,?_⟩
  · rw [ready,lowerClock _ _ _ _ v,program,←measured c]
    exact (show ∀ u m : Bool,phase m (clock u (wait m))=true by decide +kernel) c b
  intro k h
  change k<wait b at h
  rw [ready,lowerClock _ _ _ _ (by omega)]
  by_cases z : k=0
  · rw [z,Ruler.origin] at *
    have m : b=true := by cases e : b <;> simp [e,wait] at h ⊢
    change phase b (clock c 0)=false
    rw [m];cases c <;> decide +kernel
  have p : ∀ u m : Bool,∀ n : Fin 15,0<n.val → phase m (clock u n.val)=false := by
    decide +kernel
  exact p c _ ⟨k,by omega⟩ (by dsimp;omega)

theorem firstUnique {x : Row} {t u : Nat} (h : First x t) (g : First x u) : t=u := by
  by_cases a : t<u
  · have e := g.2 _ a
    rw [h.1] at e;contradiction
  by_cases b : u<t
  · have e := h.2 _ b
    rw [g.1] at e;contradiction
  omega

theorem moment (c : Bool) (d : Deck) (s t : Nat) :
    First (live c d s) t ↔ t=wait (read (live c d s) 0) :=
  ⟨fun h => firstUnique h (release c d s),fun h => h.symm ▸ release c d s⟩

end Rule30.HeadEmitter
