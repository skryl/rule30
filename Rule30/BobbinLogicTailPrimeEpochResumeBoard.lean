import Rule30.BobbinLogicTailPrimeEpochResumeGate
import Rule30.SelectorWeightedFinite

/-!
A finite row with blank tails and one raw cell per input. The gate
runs after the digit has been generated. On either branch it preserves
every prescribed count class at one common register width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Resume
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

variable {a a' s x y : Tape} {n m i j t : Nat} {b c : Bool} {w : List Nat}

def seed (w : List Nat) (a s : Tape) (m : Nat) := Weighted.boardTape w a (stock s) (89+m)
def board (w : List Nat) (a s : Tape) (m : Nat) := RingScan.row (seed w a s m)
def base (w : List Nat) := Weighted.cut w+90
def stamp (w : List Nat) (i : Nat) := Weighted.ticks w+(63+24*i)
def view (x : Row) (n t : Nat) : Tape := fun j => Rule30.run x t (↑t-↑(n+j:Nat))

theorem raw (x : Tape) (n t : Nat) :
    view (RingScan.row x) n t=drop (steps x t) n := by
  funext j
  rw [view,drop,←RingScan.run_eq,atTime,Cascade.frame,Int.zero_add]

theorem outside (w : List Nat) (a s : Tape) (m : Nat) {z : Int}
    (h : z≤ -↑(base w+m:Nat) ∨ 0<z) : board w a s m z=false :=
  Weighted.blank w a (stock s) (89+m) (by unfold base at h; omega)

theorem input (w : List Nat) (a s : Tape) (m : Nat) (l : j<w.length) :
    board w a s m (Weighted.site w j)=a j :=
  Weighted.input w a (stock s) (89+m) l

theorem projection (w : List Nat) (s : Tape) (m : Nat) (z : Int) :
    Wire (Weighted.wire w z) (fun a => board w a s m z) :=
  Weighted.fixedWire w (stock s) (89+m) z

theorem launched (s : Tape) (m : Nat) (e : Weighted.total w a=2*i+b.toNat) :
    let x := seed w a s m
    (∀j<i, Same m (drop (steps x (stamp w j)) (base w)) (stored j true s)) ∧
    Same m (drop (steps x (stamp w i)) (base w)) (stored i b s) ∧
    Future (steps x (stamp w i)) (base w) (finish b) := by
  obtain ⟨h,d⟩ := Weighted.prepared w a (stock s)
  rw [e] at h
  obtain ⟨p,u,v⟩ := contact (by unfold Weighted.cut;omega) h d
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j hj r hr
    rw [drop,seed,←Weighted.unchanged w a (stock s) (89+m)
      (stamp w j) (base w+r) (by unfold base;omega),stamp,steps_add]
    exact congrFun (p j hj) r
  · intro r hr
    rw [drop,seed,←Weighted.unchanged w a (stock s) (89+m)
      (stamp w i) (base w+r) (by unfold base;omega),stamp,steps_add]
    exact congrFun u r
  apply Race.Guard.agree (by omega) v
  intro r hr
  rw [seed,←Weighted.unchanged w a (stock s) (89+m)
      (stamp w i) r (by omega),stamp,steps_add _ (Weighted.ticks w) (63+24*i)]

theorem trajectory (s : Tape) (m : Nat) (e : Weighted.total w a=2*i+b.toNat) :
    let live := view (board w a s m) (base w)
    let T := stamp w i
    (∀j<i, Same m (live (stamp w j)) (stored j true s)) ∧
    Same m (live T) (stored i b s) ∧
    Same m (live (T+24)) (act b (stored i b s)) ∧
    Same m (live (T+26)) (test (act b (stored i b s))) := by
  obtain ⟨p,u,v⟩ := launched s m e
  obtain ⟨r,z⟩ := execute v
  have f : Same m (act b (drop (steps (seed w a s m) (stamp w i)) (base w)))
      (act b (stored i b s)) := fillLocalMany u _
  dsimp only
  simp only [board,raw,steps_add _ (stamp w i) 24,steps_add _ (stamp w i) 26,z,r]
  exact ⟨p,u,f,fillLocalMany f _⟩

def Response (live : Nat → Tape) (t : Nat) (b c : Bool) (u : Fin 8) :=
  decode (live (t+24))=value (move b c u) c ∧
    live (t+26) 2=(!c) ∧
    live (t+27) 4=(live (t+26) 4 ^^ enable c u)

theorem gate (l : 4≤m) (g : Clear s) (e : Weighted.total w a=2*i+b.toNat) :
    Response (view (board w a s m) (base w)) (stamp w i) b b (phase i) := by
  obtain ⟨_,p,h⟩ := launched s m e
  have z : Same 4 (drop (steps (seed w a s m) (stamp w i)) (base w)) (code b (phase i)) :=
    fun r hr => (p r (by omega)).trans (codeAt g i b r hr)
  simp only [Response,board,raw,steps_add _ (stamp w i) 24,steps_add _ (stamp w i) 26,
    steps_add _ (stamp w i) 27]
  exact executeGate h z

private theorem compare {s t : Tape} (h : Same m x s) (p : Same m y t) :
    Same m x y ↔ Same m s t :=
  ⟨fun e => h.symm.trans (e.trans p),fun e => h.trans (e.trans p.symm)⟩

/-- The size and position of this memory do not depend on either
assignment. The contact date depends on the generated quotient. -/
theorem precision (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧ ∀ (w : List Nat) (a a' : Tape) (i j : Nat) (b c : Bool),
      Weighted.total w a=2*i+b.toNat → Weighted.total w a'=2*j+c.toNat →
      (Same m (view (board w a empty m) (base w) (stamp w i+26))
        (view (board w a' empty m) (base w) (stamp w j+26)) ↔
      Weighted.total w a%2^(k+5)=Weighted.total w a'%2^(k+5)) := by
  obtain ⟨m,l,g,h⟩ := hierarchy k
  refine ⟨m,l,g,?_⟩
  intro w a a' i j b c e f
  rw [e,f]
  exact (compare (trajectory empty m e).2.2.2 (trajectory empty m f).2.2.2).trans (h i j b c)

end Field.Pair.Prime.Epoch.Half.Memory.Resume
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
