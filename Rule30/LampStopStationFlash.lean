import Rule30.LampStopStationWatchHit

/-!
Three simultaneous low cells at the gate. Checking every tick requires
neither a timer nor any record of past samples to stop on first match.
After one initial miss, the match occurs exactly 29 ticks before the
unique report on site 3.
-/
namespace Rule30.LampStop.Station.Flash
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def light (y : Row) := y 15=false ∧ y 21=false ∧ y 22=false
def first (x : Row) (t : Nat) := light (run x t) ∧ ∀ s<t,¬light (run x s)

variable {x : Row} {k t z n s : Nat}


private def check (s u t : Nat) :=
  let v := evolve u t
  v.testBit (26-s-t)=false ∧ v.testBit (32-s-t)=false ∧ v.testBit (33-s-t)=false

private theorem sense (h : Has x (-11+↑s) n z) (u : s+t≤26) (w : 34+t≤n+s) :
    light (run x t) ↔ check s z t := by
  have r := h.after (m:=34-s-t) t (by omega)
  rw [light,check,r _ (by omega),r _ (by omega),r _ (by omega),
      show (-11:Int)+↑s+↑t+↑(26-s-t:Nat)=15 by omega,
      show (-11:Int)+↑s+↑t+↑(32-s-t:Nat)=21 by omega,
      show (-11:Int)+↑s+↑t+↑(33-s-t:Nat)=22 by omega]

private theorem startTable : ∀ p : Fin 128, choose p.val=0 ∨ choose p.val=2 →
    let u := Watch.data p.val
    (∀ j : Fin 4,check 0 u j.val ↔ choose p.val=2 ∧ j.val=3) ∧
    (choose p.val=0 → agree 30 (evolve u 4) 0x27d86571=true) := by unfold check;decide +kernel

private theorem finalTable : ∀ j : Fin 64,∀ i : Fin 7,
    ¬check 4 (join 1 30 0x27d86571 j.val) i.val := by unfold check;decide +kernel

private theorem tail (h : Has x (-7) 30 0x27d86571) (m : t≤6) : ¬light (run x t) := by
  let u := Fresh.window x 23 6
  have a : Has x (-7+↑(30:Nat)) 6 u := fun _ hi => Fresh.window_bit x 23 hi
  rw [sense (s:=4) (h.append a) (by omega) (by omega)]
  exact finalTable ⟨_,Fresh.window_lt x 23 6⟩ ⟨_,by omega⟩

theorem trial (h : Primed x) (p : delay x=0 ∨ delay x=2) (l : t<11)
    (m : delay x=0 ∨ t≤3) :
    light (run x t) ↔ delay x=2 ∧ t=3 := by
  obtain ⟨u,v⟩ := startTable ⟨_,Nat.mod_lt _ (by decide)⟩ p
  have a := Watch.input h
  by_cases q : t<4
  · rw [sense (s:=0) a (by omega) (by omega)]
    exact u ⟨_,q⟩
  have e : delay x=0 := by omega
  have y := tail (t:=t-4) ((a.after (m:=30) 4 (by decide)).replace
    (by decide) (v e)) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at y
  exact iff_of_false y (by omega)

theorem quiet (h : Primed x) (e : eligible x k) (l : t<11*k) : ¬light (run x t) := by
  have d : delay (run x (11*(t/11)))=0 := by
    have a := e (t/11) (by omega)
    simp only [issued,choice,decide_eq_false_iff_not] at a
    exact Classical.byContradiction a
  have q := trial (t:=t%11) (h.visit (k:=t/11) (fun i w => e i (by omega)))
    (Or.inl d) (by omega) (Or.inl d)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
  exact fun u => by have v := (q.mp u).1;omega

theorem hit (h : Primed x) (e : First (issued x) k) (l : 0<k) :
    first x (11*k+3) ∧ arrival x k=11*k+32 := by
  obtain ⟨a,b,c⟩ := (Lead.timing h e).resolve_right (by omega)
  have p (j : Nat) (m : j≤3) : light (run x (11*k+j)) ↔ j=3 := by
    rw [run_add,trial (h.visit e.2) (Or.inr a) (by omega) (Or.inr m)]
    exact and_iff_right a
  refine ⟨⟨(p 3 (by decide)).mpr rfl,?_⟩,by omega⟩
  intro s w
  by_cases g : s<11*k
  · exact quiet h e.2 g
  rw [show s=11*k+(s-11*k) by omega,p _ (by omega)]
  omega

theorem report (h : Primed x) (l : eligible x 1) :
    first x t ↔ reports x (t+29) := by
  rw [h.exact.2.2.2]
  have valid : ∀ k,First (issued x) k → 0<k := by
    intro k f
    exact Nat.le_of_not_lt (fun m => Bool.false_ne_true ((l _ m).symm.trans f.1))
  constructor
  · intro a
    have u : ∃ k,issued x k=true := by
      apply Classical.byContradiction
      intro e
      have w : eligible x (t+1) := fun j _ =>
        Bool.eq_false_iff.mpr (fun y => e ⟨j,y⟩)
      exact quiet h w (by omega) a.1
    obtain ⟨k,e⟩ := earliest u
    obtain ⟨y,z⟩ := hit h e (valid _ e)
    exact ⟨k,e,by
      have m : ¬t<11*k+3 := fun s => y.2 t s a.1
      have n : ¬11*k+3<t := fun s => a.2 _ s y.1
      omega⟩
  rintro ⟨k,e,m⟩
  obtain ⟨y,z⟩ := hit h e (valid _ e)
  rwa [show t=11*k+3 by omega]

theorem together (h : Primed x) (l : eligible x 4) :
    first x t ↔ Watch.first x t := by
  rw [Watch.report h l,report h (fun i m => l i (by omega))]

end Rule30.LampStop.Station.Flash
