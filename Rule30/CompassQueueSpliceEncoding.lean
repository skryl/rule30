import Rule30.CompassQueueSpliceRun
import Rule30.CompassQueueEncoding

/-! An input-dependent word directly below a fixed upper cut, with
the period-five tail on the left and the blank tail on the right.
The output patch includes the actual prelaunch Rule 30 evolution.
All choices of payload give the same logical transition law. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
open CTS (Program next initial)
open Plan (Target)
open Pulse (Word)

def cut (p : Program) (k : Nat) (v : Word) := (panel p).tap k-↑v.length
def write (a : Int) (v : Word) : Row := fun i => (v[(i-a).toNat]?).getD false
def mount (p : Program) (k : Nat) (v : Word) :=
  insert p 0 k (cut p k v) (by unfold cut;omega) (write (cut p k v) v)

theorem installed (p : Program) (k : Nat) (v : Word) : (mount p k v).Enabled p :=
  ⟨rfl,rfl⟩

theorem literal (p : Program) (k : Nat) (v : Word) (j : Nat) (h : j<v.length) :
    (mount p k v).u (cut p k v+↑j)=v[j] := by
  change patch p 0 k _ _ _=_
  rw [patch,if_neg (by omega),if_pos (by unfold cut;omega),write,
    show (cut p k v+↑j-cut p k v).toNat=j by omega,List.getElem?_eq_getElem h]
  rfl

def edge : Period where
  bits := List.ofFn fun i : Fin 5 => decide (2≤i.val)
  positive := by simp

def gate (p : Program) (k : Nat) (v w : Word) :=
  cut p k v-3*↑((panel p).P*launch 0 w)

theorem before (p : Program) (k : Nat) (v w : Word) (i : Int)
    (h : i<gate p k v w) :
    (mount p k v).deck 0 w i=edge.read (gate p k v w-i-1).toNat := by
  unfold gate at h ⊢
  change Ruler.frame (mount p k v).u ((panel p).P*launch 0 w) i=_
  have eq : Ruler.frame (mount p k v).u ((panel p).P*launch 0 w) i=
      Ruler.frame (wall (cut p k v)) ((panel p).P*launch 0 w) i := by
    apply light_cone
    intro r _ hi
    change patch p 0 k _ _ r=_
    rw [patch,if_pos (by omega)]
  rw [eq,travel]
  simp only [Period.read,edge,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,wall]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem after (p : Program) (k : Nat) (v w : Word) (i : Int)
    (h : stop p<i) : (mount p k v).deck 0 w i=false := by
  have a := (panel p).geometry k
  have b : (panel p).source= -2 := rfl
  have hi : (panel p).tap k≤i := by unfold stop at h;omega
  rw [deck,(mount p k v).preserved _ _ hi]
  change (panel p).stream (0+launch 0 w) i=false
  rw [Nat.zero_add]
  exact outside _ _ _ (.inr h)

def sheet (p : Program) (k : Nat) (v w : Word) :=
  List.ofFn fun i : Fin (stop p+1-gate p k v w).toNat =>
    (mount p k v).deck 0 w (gate p k v w+↑i.val)

def code (p : Program) (k : Nat) (f : Word → Word) : Encoding where
  left := edge
  right := Watched.code.right
  start w := gate p k (f w) w
  data w := sheet p k (f w) w

theorem encoded (p : Program) (k : Nat) (f : Word → Word) (w : Word) :
    (code p k f).row w=(mount p k (f w)).deck 0 w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    exact (before _ _ _ _ _ h).symm
  split
  · simp only [sheet,List.get_eq_getElem,List.getElem_ofFn]
    rw [show gate p k (f w) w+↑(i-gate p k (f w) w).toNat=i by omega]
  rename_i h
  simp only [sheet,List.length_ofFn] at h
  rw [after _ _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem observer (p : Target) (k : Nat) (f : Word → Word) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, (mount p.prog k (f w)).Report p.prog.size (data p.prog).length
        p.mark.val m ((code p.prog k f).row w) := by
  rw [encoded]
  exact (mount p.prog k (f w)).marked (installed ..) w

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice
