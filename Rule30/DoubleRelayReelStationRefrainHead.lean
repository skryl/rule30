import Rule30.DoubleRelayReelStationRefrainVeto

/-! The intermediate 110 is live. Both one sites feed the next
register. Either single-site erasure suffices for permanent silence. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join)
open Routing.Op (LeftEq readied)
open Feed (restore)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def cut (x : Row) (b : Bool) := Recurrent.toggle (run x 12213) (11+b.toNat)
def silence (x : Row) (b : Bool) := trial x (cut x b) 12213
def shortened (b : Bool) := 11 ^^^ (1 <<< b.toNat)
def result (b : Bool) (r : Nat) :=
  evolve (join 1 30 (join 1 26 771637 (shortened b)) r) 15
def pair (b : Bool) (r : Nat) : Nand.Pair := (!b,b && (result b r).testBit 7)

variable {x y : Row} {p : Nand.Pair}

theorem oneSite (x : Row) (b : Bool) (j : Int) : cut x b j≠run x 12213 j ↔ j=11+b.toNat :=
  Recurrent.toggle_one _ _ _

private theorem west (g : Live x flow 0 idle true) (b : Bool) :
    LeftEq (Fir.view (cut x b) 11) ((restore true).load (tape flow 1)) := by
  have a : LeftEq (Fir.view (run x 12213) 11) ((restore true).load (tape flow 1)) :=
    g.ready.receive.1
  intro j l
  rw [←a _ l,Fir.view,Fir.view]
  exact if_neg (by omega)

private theorem front (g : Live x flow 0 idle true) (b : Bool) :
    Has (Fir.view (cut x b) 11) 0 4 (shortened b) := by
  have a : Has (Fir.view (run x 12213) 11) 0 4 11 := g.ready.receive.2
  have z := Recurrent.changed a b.toNat
  have e : Recurrent.toggle (Fir.view (run x 12213) 11) (0+b.toNat)=Fir.view (cut x b) 11 := by
    funext j
    simp only [Recurrent.toggle,Fir.view,cut, show (11:Int)+j=11+b.toNat ↔ j=b.toNat by omega,Int.zero_add]
  rwa [e] at z

set_option maxHeartbeats 30000000 in
theorem alternatives (b : Bool) (r : Fin 256) :
    agree 8 (result b r.val) (Feed.row (pair b r.val) true)=true := by
  decide +revert +kernel

theorem transfer (g : Live x flow 0 idle true) (b : Bool) :
    ∃r : Fin 256,Live (run (cut x b) 15) flow 1 (pair b r.val) true := by
  obtain ⟨a,c⟩ := readied (Feed.safe true) (west g b)
  have e : (restore true).turn (Fir.view (cut x b) 11)=run (cut x b) 15 := by
    funext j
    rw [Routing.Op.turn,Fir.view_run,Fir.view,show (restore true).width=26 by rfl,
      show (restore true).ticks=15 by rfl]
    congr 1
    omega
  rw [e] at c
  have v : Has (Fir.view (cut x b) 11) (-26) 26 771637 := a
  obtain ⟨r,h⟩ := more (v.append (front g b)) 8
  have d := (h.after (m:=8) 15 (by decide)).replace (Nat.le_refl _) (alternatives b r)
  refine ⟨r,c,?_⟩
  intro j l
  rw [d _ l,Fir.view_run,Fir.view]
  congr 1
  omega

private theorem off (u : Live x flow 1 p true) (h : (p.1 && p.2)=false) (k : Nat) : ¬marked x k := by
  cases k with
  | zero => rw [markedAt u];simp [Feed.update,Feed.input,Nand.update,h]
  | succ k =>
    have a := u.next
    rw [show flow 1=false by decide] at a
    rw [show k+1=1+k by omega,shifted,Nat.mul_one,lock a
      (fun j l => by simp [flow,show j≠0 by omega])]
    simp [Feed.update,Feed.input,Nand.update,h]

theorem silent (g : Live x flow 0 idle true) (b : Bool) (t : Nat) :
    ¬watch (run (cut x b) 15) t := by
  obtain ⟨r,e⟩ := transfer g b
  rw [e.heard]
  rintro ⟨k,_,z⟩
  exact off e (by cases b <;> simp [pair]) k z

theorem earlier (x : Row) (b : Bool) (s : Nat) (l : s<period+668) :
    silence x b s sensor=run x s sensor := by
  rw [silence,trial]
  split
  · rfl
  have e : ∀j,j<0 → cut x b j=run x 12213 j := fun _ h => if_neg (by omega)
  rw [linked e _ (by unfold period at l;omega),show 12213+(s-12213)=s by omega]

theorem vetoHead (g : Live x flow 0 idle true) (b : Bool) (t : Nat) :
    ¬observed (silence x b) t ∧ ¬lamp.fires (silence x b t) := by
  have a : ¬observed (silence x b) t := by
    by_cases d : t<period
    · rw [Siren.barrier (a:=silence x b) (d:=run x) (earlier x b)
        (fun u => by rw [run_add,g.next.ready.blank]) d]
      exact (first g).2 t (by unfold period at d;omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    rw [show period+u=12213+(15+u) by unfold period;omega,silence,Wire.atTrial,Wire.resume]
    exact silent g b u
  refine ⟨a,?_⟩
  by_cases l : t<12213
  · rw [silence,trial,if_pos l]
    exact fun e => (first g).2 t (by omega) (lamp.confirmed e)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [silence,Wire.atTrial] at a
  rw [silence,trial,if_neg (by omega),Nat.add_sub_cancel_left]
  exact fun e => a (lamp.confirmed e)

end Rule30.DoubleRelay.Reel.Station.Refrain
