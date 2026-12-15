import Rule30.Quad.GliderGuardLimit
import Rule30.CompassTriadFinite

/-! Nonregularity on the physical patch itself. Read the initial row
from ray −1 to the left edge of the program. Both exteriors and the
entire positive header are fixed. Blocks of 23 instructions reset
the phase, so a common suffix has exactly the same raw bits. -/
namespace Rule30.Quad.Glider.Guard
open Packet Choice
open List (replicate)

def patch (w : Program) : List Bool := (List.range (18532*w.length)).map
  (fun i => seed w (-1-↑i))

theorem width (w : Program) : (patch w).length=18532*w.length := by simp [patch]

theorem bit (w : Program) (i : Nat) (h : i<(patch w).length) :
    (patch w)[i]=seed w (-1-↑i) := by unfold patch at *;rw [List.getElem_map,List.getElem_range]

theorem front (w v : Program) (i : Nat) (h : i<18532*w.length) :
    seed (w++v) (-1-↑i)=seed w (-1-↑i) := by
  rw [seed,seed,if_pos (by omega),if_pos (by omega),road,road,code,code,
    opcode,opcode,List.getElem?_append_left (by omega)]

theorem rear (w v : Program) (n i : Nat) (e : w.length=23*n) :
    seed (w++v) (-1-↑(18532*w.length+i))=seed v (-1-↑i) := by
  let k : Int := -1-↑i
  let r := (-1-k).toNat/9266
  have u : (-1-(-1-↑(18532*w.length+i)):Int).toNat/9266=r+46*n := by
    unfold r k;omega
  have g : code (w++v) (r+46*n)=code v r := by
    rw [code,code,opcode,opcode,List.getElem?_append_right (by omega),
      show (r+46*n)/2-w.length=r/2 by omega,Op.card,Op.card,show (r+46*n)%2=r%2 by omega]
  rw [seed,seed,if_pos (by omega),if_pos (by omega),road,road,u,g,
    show -1-↑(18532*w.length+i)-site 0 (r+46*n)=k-site 0 r by unfold k site;omega]
  exact lane_eq _ _ (by unfold r k;omega)

theorem join (w v : Program) (n : Nat) (e : w.length=23*n) :
    patch (w++v)=patch w++patch v := by
  apply List.ext_getElem
  · rw [width,List.length_append,List.length_append,width,width];omega
  intro i h _
  by_cases f : i<(patch w).length
  · rw [List.getElem_append_left f,bit,bit,front _ _ _ (by rwa [width] at f)]
  rw [List.getElem_append_right (by omega),bit,bit]
  rw [width] at f ⊢
  exact (show seed (w++v) (-1-↑i)=seed v (-1-↑(i-18532*w.length)) by
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt f)] using rear w v n (i-18532*w.length) e)

/-- A finite classifier on the actual physical bits is impossible even
if correctness is required only for these two runs of equal-phase words. -/
theorem nonregular {S : Type} (start : S) (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ n m,done ((patch (word (23*n) (23*m))).foldl read start)=true ↔
      alarm (seed (word (23*n) (23*m)))) :
    ∃ f : Nat → S,∀ i j,f i=f j → i=j := by
  let f := fun n => (patch (replicate (23*n) .inc)).foldl read start
  have apart (i j : Nat) (v : i<j) (h : f i=f j) : False := by
    have g := (ok i j).mpr ((compare _ _).mpr (by omega))
    have a : done ((patch (word (23*j) (23*j))).foldl read start)=true := by
      unfold f at h
      rw [word,join _ _ j (by simp),List.foldl_append,←h]
      rwa [word,join _ _ i (by simp),List.foldl_append] at g
    have z := (compare _ _).mp ((ok j j).mp a)
    omega
  refine ⟨f,fun i j h => ?_⟩
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (apart _ _ v h)
  · exact v
  exact False.elim (apart _ _ v h.symm)

theorem no_automaton (k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k)
    (done : Fin k → Bool)
    (ok : ∀ w,done ((patch w).foldl read start)=true ↔ alarm (seed w)) : False := by
  obtain ⟨f,h⟩ := nonregular start read done (fun _ _ => ok _)
  have e := Rotor.Front.Pair.Compass.Triad.numbers (fun i => (f i).val) (k+1) k
    (fun i _ => (f i).isLt) (fun i j _ _ g => h i j (Fin.ext g))
  omega

end Rule30.Quad.Glider.Guard
