import Rule30.HiddenTileHollyFourStationPeriod

/-! A complete four-slot head test fits inside the original return time.
The two Holly detectors continue to recognize the all-zero state.
The proof applies at every ordinary tick, even after restarting from
an edited head contact with an arbitrary remaining program index. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station

variable {x y : Row} {i : Value} {p : Program} {o : Op} {n t k : Nat}

theorem Round.blank (g : Round x i o y) : run x 902 sensor=false := by
  have a := (Home.sent (y:=cold (arm 5752 (last o y))) g).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j l u
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (r : Nat) (j : Int) : run (fun _ => false) r j=false := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Round.shows (g : Round x 4 o y) : detector.fires (run x 965) := by
  have q : Launched (start x) 5752 0 (last o y) := g.signal
  rw [fires]
  intro j l u
  change start x j=Home.signal j
  rw [Home.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have a := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at a

theorem Ready.hears (g : Ready x p n i) (k u : Nat) (l : u≤52117) :
    run x (anchor k+u) sensor=beat (label (state (maps p) n i k)) u := by
  have a := (g.after k).round.signal.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,orbit,←run_add _ (period*k),←run_add] at a
  exact a

theorem Ready.pulse (g : Ready x p n i) (k : Nat) :
    run x (mark k) sensor=decide (state (maps p) n i k≠4) := by
  rw [show mark k=anchor k+326 by unfold anchor mark;omega,g.hears k _ (by decide)]
  exact (by decide : ∀u : Value,beat (label u) 326=decide (u≠4)) _

theorem Ready.excluded (g : Ready x p n i) (h : found x t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (state (maps p) n i k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears _ _ (by omega)]
  intro r
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,run_add]
  exact (g.after k).round.blank

theorem Ready.vertical (g : Ready x p n i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t-965)/period
    have a : anchor k≤t ∧ t<anchor (k+1) := by unfold k anchor period;omega
    have b : t≤anchor k+51791 := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h a.2 (by unfold anchor period at *;omega)
    have w := sync (label (state (maps p) n i k)) (t-anchor k) (by
      intro j
      rw [←g.hears _ _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.1]
      exact h _ (by omega))
    exact ⟨k,by omega,Home.distinct _ _ w.2⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [g.hears _ _ (by omega),e]
  rfl

theorem Ready.spatial (g : Ready x p n i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,rfl,e⟩
  have h := (g.after k).round
  rw [e] at h
  rw [anchor,run_add]
  exact h.shows

end Rule30.HiddenTile.Holly.Home.Four.Station
