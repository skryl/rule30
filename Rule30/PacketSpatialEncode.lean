import Rule30.PacketSpatialSearch
import Rule30.Simulation

/-!
The computed western period gives a finite common exterior for any
family sharing the same negative cells and a blank right exterior.
The middle may vary arbitrarily with the input.
-/
namespace Rule30.Diagonal.Packets.Spatial

def cut (r : Row) (n w : Nat) := n+(scan r (-1-n) w).start
def span (r : Row) (n w : Nat) := (scan r (-1-n) w).period

def encode (r : Row) (n w m : Nat) (f : List Bool → Row) : Encoding where
  left := ⟨List.ofFn (fun i : Fin (span r n w) => r (-1-↑(cut r n w+i.val))),
    by rw [List.length_ofFn];exact Nat.succ_pos _⟩
  right := ⟨[false],by decide⟩
  start _ := -↑(cut r n w)
  data u := List.ofFn (fun i : Fin (cut r n w+m) => f u (-↑(cut r n w)+↑i.val))

theorem budget (r : Row) (n w m : Nat) (f : List Bool → Row) (u : List Bool) :
    ((encode r n w m f).data u).length+(encode r n w m f).left.bits.length≤n+m+2^w := by
  have p := (scan_bound r (-1-n) w).1
  simp only [encode,List.length_ofFn,span,cut]
  unfold Cycle.stop at p
  omega

variable {r : Row} {n w : Nat}

theorem Determined.repeat (h : Determined r (-1-n) w) (k : Nat) :
    r (-1-↑(cut r n w+k+span r n w))=r (-1-↑(cut r n w+k)) := by
  have p := h.cycle k
  dsimp only [Cycle.stop] at p
  let c := scan r (-1-n) w
  change r (-1-↑(n+c.start+k+c.period))=r (-1-↑(n+c.start+k))
  rw [show (-1:Int)-↑(n+c.start+k+c.period)= -1-n-↑(c.start+c.period)-k by omega,
    show (-1:Int)-↑(n+c.start+k)= -1-n-c.start-k by omega]
  exact p

theorem Determined.reduce (h : Determined r (-1-n) w) (k : Nat) :
    r (-1-↑(cut r n w+k%span r n w))=r (-1-↑(cut r n w+k)) := by
  have pos : 0<span r n w := Nat.succ_pos _
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k<span r n w
    · rw [Nat.mod_eq_of_lt e]
    have p := ih (k-span r n w) (by omega)
    rw [show (k-span r n w)%span r n w=k%span r n w by
      exact (Nat.mod_eq_sub_mod (by omega)).symm] at p
    rw [p,←h.repeat (k-span r n w),show cut r n w+(k-span r n w)+span r n w=cut r n w+k by omega]

theorem Determined.encoded (h : Determined r (-1-n) w) {m : Nat} {f : List Bool → Row}
    (u : List Bool) (left : ∀ j<0, f u j=r j)
    (right : ∀ j, (m:Int)≤j → f u j=false) :
    (encode r n w m f).row u=f u := by
  funext j
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i l
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.reduce,show (-1:Int)-↑(cut r n w+(-↑(cut r n w)-j-1).toNat)=j by omega,
      left _ (by omega)]
  split
  · rw [show -(↑(cut r n w):Int)+↑(j- -↑(cut r n w)).toNat=j by omega]
  rw [right _ (by omega)]
  simp [Period.read]

end Rule30.Diagonal.Packets.Spatial
