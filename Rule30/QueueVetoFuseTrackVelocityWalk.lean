import Rule30.QueueVetoFuseTrackVelocityFit

/-! A slow prefix can only be followed by slow prefixes. If the
terminal prefix is fast then the entire path was fast. The separate
potentials telescope for an arbitrary duration. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {a b q : Int} {i j t : Nat}

def Charge (t : Nat) (a b : Int) (u v : Nat) :=
  (v<4096 → u<4096 ∧ 26*↑t+↑u≤3*(b-a)+↑v) ∧
  (4096≤u → 4096≤v ∧ b+↑u≤a+↑v)

theorem unit {u v : Record} (h : Allow v u) :
    Charge 1 (b+1-↑(shift v u)) b u.cost v.cost := by
  unfold Charge
  unfold Allow at h
  split at h <;> omega

theorem Charge.join {u v w : Nat} {d : Int} (h : Charge t a b u v)
    (g : Charge 1 b d v w) : Charge (t+1) a d u w := by
  unfold Charge at *
  omega

theorem walk (l : i<size) (h : Fits (run x t) b (node i)) :
    ∃ j a,j<size ∧ Fits x a (node j) ∧ Charge t a b (node j).cost (node i).cost := by
  induction t generalizing b i with
  | zero => exact ⟨i,b,l,h,by unfold Charge;omega⟩
  | succ t ih =>
    obtain ⟨p,g⟩ := (closed l).2.2 _ (short (run x t) (b+↑(node i).n))
    rw [run] at h
    obtain ⟨j,a,l,h,v⟩ := ih p (h.previous g)
    exact ⟨j,a,l,h,v.join (unit g.2.2.2.1)⟩

/-- Any fast prefix forces a linear lower bound on all past
displacements, regardless of the information on its east. -/
theorem fast (g : History.Spot x q a) (l : i<size) (h : Fits (run x t) b (node i))
    (u : (node i).cost<4096) : 26*↑t≤3*(b-a)+3455 := by
  obtain ⟨j,r,w,k,c⟩ := walk l h
  have v := k.exactSite (closed w).1 g
  have m := (closed l).1.2.2.2.2.2
  have e := (c.1 u).2
  omega

/-- A slow prefix at an earlier time makes the future advance
uniformly bounded, regardless of how long the path lasts. -/
theorem slow (g : History.Spot x q a) (l : i<size) (h : Fits (run x t) b (node i))
    (u : ∀ j,j<size → Fits x a (node j) → 4096≤(node j).cost) : b≤a+164 := by
  obtain ⟨j,r,w,k,c⟩ := walk l h
  obtain rfl := k.exactSite (closed w).1 g
  have m := (closed l).1.2.2.2.2.2
  have e := u j w k
  have z := c.2 e
  omega

end Rule30.QueueVeto.FuseTrack.Velocity
