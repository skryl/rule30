import Rule30.QuickLibraryPulseDeckEncoding
import Rule30.QuickLibraryPulseDeckReach

/-!
For an eventually periodic script there is an initial left period
that works for every finite register and payload. No terminal card
or time bound occurs in this version.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck

def Cyclic (p : Script) (i m : Nat) := ∀ k≥i, p (k+m)=p k

theorem Cyclic.tape (h : Cyclic p i m) : Deck.tape p (i+m)=Deck.tape p i := by
  have same (n k : Nat) (le : i≤k) : build p (k+m) n=build p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [build,build,h k le,show k+m+1=k+1+m by omega,ih _ (by omega)]
  funext j
  exact congrFun (same _ _ (Nat.le_refl i)) j

open Diagonal.Packets.Spatial

/-- The period is a property of the program alone. -/
theorem Cyclic.exterior (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, 0<b ∧ a+b≤104*(i+m)+2^(208*(i+m)) ∧
      ∀ j≥a, Deck.tape p 0 (j+b)=Deck.tape p 0 j := by
  let x := start p (load false 0)
  have left : ∀ l : Int, l ≤ -↑(104*(i+m):Nat)-1 →
      Diagonal.Packets.Ground.right x (104*(i+m)) l =
      Diagonal.Packets.Ground.right x (104*i) (l+↑(104*m:Nat)) := by
    intro l hl
    unfold Diagonal.Packets.Ground.right x
    rw [orbit p (loaded false 0),orbit p (loaded false 0),h.tape,seed,seed,if_pos (by omega),if_pos (by omega),
      show l+↑(104*m:Nat)+↑(104*i:Nat)=l+↑(104*(i+m):Nat) by omega]
  have d := determines (by omega : 0<104*m) (by omega : 104*m+2*(104*i)≤2*(104*(i+m))) left
  obtain ⟨r,b,u,v,f⟩ := d.repeats
  refine ⟨104*(i+m)+r,b,u,by rw [show 208*(i+m)=2*(104*(i+m)) by omega];omega,?_⟩
  intro j hj
  have a := f (-1-↑j) (by omega)
  unfold x start at a
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show ((-1:Int)-(-1-↑j-↑b)).toNat=j+b by omega,show ((-1:Int)-(-1-↑j)).toNat=j by omega] at a
  exact a

def cycle (p : Script) (a b : Nat) (pos : 0<b) : Period :=
  ⟨List.ofFn (fun i : Fin b => tape p 0 (a+i.val)),by rw [List.length_ofFn];exact pos⟩

variable {p : Script} {a b : Nat}

private theorem periodic (pos : 0<b) (repeats : ∀ j≥a,tape p 0 (j+b)=tape p 0 j)
    (j : Nat) : (cycle p a b pos).read j=tape p 0 (j+a) := by
  simp only [cycle,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases lt : j<b
    · rw [Nat.mod_eq_of_lt lt,Nat.add_comm]
    rw [Nat.mod_eq_sub_mod (by omega),ih (j-b) (by omega),
      ←repeats (j-b+a) (by omega),show j-b+a+b=j+a by omega]

theorem Cyclic.encoding {i m : Nat} (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, ∃ hb : 0<b, a+b≤104*(i+m)+2^(208*(i+m)) ∧
      ∀ v u, let q := box (Deck.tape p 0) a (record v u)
        let row := (frame (cycle p a b hb)).row q
        row=start p (initial v u) ∧
        (Halts (advance p) (done p) (0,initial v u) ↔ alarm.eventually row) ∧
        (∀ k, Ready (run row (104*k)) (p k) (Deck.tape p (k+1))
          (control p (initial v u) k) (word p (initial v u) k) ∧
          Watched.Top (word p (initial v u) k) (13+u.length+104*k)) := by
  obtain ⟨a,b,l,t,e⟩ := h.exterior pos
  refine ⟨a,b,l,t,fun v u => ?_⟩
  have ok : Reg v (initial v u) := loaded _ _
  dsimp only
  rw [boxed _ _ _ (periodic l e),pack_record]
  exact ⟨rfl,correct p ok,fun k => ⟨running p ok k,grows p (top v u) k⟩⟩

def scanner : Script := fun _ => .probe

theorem scanner_cyclic : Cyclic scanner 0 1 := fun _ _ => rfl

theorem scan (v : Bool) (y k : Nat) :
    let w := load v y
    let t := 104*k
    let row := start scanner w
    run row (t+104) 2=(!run row t 2 && response (word scanner w k >>> 13)) ∧
    (alarm.fires (run row t) ↔ run row t 2=true) := by
  have h := running scanner (loaded v y) k
  dsimp only
  rw [run_add,h.control]
  refine ⟨(h.armed.atTime 104 2).trans h.register.probed,?_⟩
  rw [h.report]
  exact and_iff_right rfl

end Rule30.Quick.Seven.Library.Pulse.Deck
