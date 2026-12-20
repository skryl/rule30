import Rule30.BobbinRelayLatchAlarm

/-!
Two literal input cells generate the persistent bit. The entire
controller, including every subsequent test, is independent of
both input cells. The material is a finite patch for any finite
list of batches followed by a recurring batch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Birch (Exterior Returns)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {s : Script} {p q : Bool} {j n d : Nat}

def lead (s : Script) := view (Ring.setup false (Station.back false (supply (rail s) 0))) (-2550)
def board (s : Script) (p q : Bool) := Gate.load (lead s) p q

theorem wired (s : Script) : Gate.Wired (lead s) false (supply (rail s) 0) := by
  intro i _
  rw [lead,view,view,show (-2550:Int)+(2550+i)=i by omega]

theorem active (s : Script) (p q : Bool) :
    Aligned (run (board s p q) 5525) (rail s) 0 (code (p && q)) := by
  have g := Gate.restored (wired s) p q
  rw [Bool.false_xor] at g
  exact g

theorem bit (s : Script) (p q : Bool) : run (board s p q) 13 2562=(p && q) :=
  Gate.contact (wired s) p q

theorem separated (s : Script) (p q a b : Bool) (i : Int) :
    board s p q i≠board s a b i ↔ (i=2568 ∧ p≠a) ∨ (i=2570 ∧ q≠b) :=
  Gate.orthogonal _ _ _ _ _ _

theorem heldBit (a : hit s (p && q) j=false) :
    run (board s p q) (5525+switchAt s j) 4653=(!run (board s p q) 13 2562) := by
  rw [bit,run_add]
  exact returned (active s p q) a

theorem allTicks (s : Script) (p q : Bool) (t : Nat) :
    let accept := ∃u,t=5525+u ∧ rings s (p && q) u
    (found (board s p q) t ↔ accept) ∧
    (detector.fires (run (board s p q) t) ↔ accept) := by
  dsimp only
  have g := active s p q
  by_cases l : t<5525
  · have u : ¬found (board s p q) t := by
      intro h
      let d := 6490-t
      have e : t+d=5525+anchor 0 := by unfold d anchor;omega
      apply conflict (label (code (p && q))) (d:=d) (by unfold d;omega)
      · intro i
        rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add]
        exact g.hears 0 _ (by omega)
      intro _
      rw [←h _ (by unfold d;omega),show t+(d-63)=5525+(period*0+902) by unfold d;omega,
        run_add]
      exact g.blank 0
    have z : ¬∃u,t=5525+u ∧ rings s (p && q) u := by rintro ⟨u,rfl,_⟩;omega
    exact ⟨iff_of_false u z,iff_of_false (fun h => u (confirmed h)) z⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5525≤t by omega)
  have z := signal g k
  simpa only [found,←run_add,←Nat.add_assoc,Nat.add_left_cancel_iff,exists_eq_left'] using z

theorem exterior (r : Repeats (rail s) n d) :
    ∃a p,0<p ∧ Exterior (board s false false) a p := by
  have u : Returns (view (board s false false) (-1)) (5525+period*n) (period*d) := by
    intro i l
    rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,Nat.add_assoc,
      ←Nat.mul_add,run_add,run_add _ 5525]
    have g := active s false false
    rw [period,g.returned (n+d) _ (by omega),g.returned n _ (by omega),Nat.zero_add,
      Nat.zero_add,r.same]
  obtain ⟨a,p,l,_,e⟩ := u.exterior (Nat.mul_pos (by decide) r.1)
  refine ⟨a+1,p,l,?_⟩
  intro k
  have h := e k
  rwa [view,view,show (-1:Int)+(-1-↑(a+k+p))= -1-↑(a+1+k+p) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at h

def install (s : Script) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => board s false false (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (2580+a) => board s (letter w 0) (letter w 1) (-↑a+↑i.val)

theorem physical (v : List Batch) (z : Batch) :
    let s := eternal v z
    ∃e : Encoding,∀p q,e.row [p,q]=board s p q := by
  obtain ⟨a,d,l,u⟩ := exterior (recurring v z)
  let s := eternal v z
  refine ⟨install s a d l,?_⟩
  intro p q
  funext i
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i h
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [u.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    exact Decidable.byContradiction (fun e => by
      have g := (separated s false false p q i).mp e
      omega)
  split
  · rw [show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
    rfl
  have g : 2580≤i := by omega
  rw [board,Finite.clear _ _ _ _ g]
  simp [Period.read]

end Rule30.ForwardLoom.Bobbin.Relay.Latch
