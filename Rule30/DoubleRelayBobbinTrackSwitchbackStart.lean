import Rule30.DoubleRelayBobbinTrackSwitchbackInput

/-! Install the gate at its first question. The state of site 224
itself chooses the response. All larger sites are free. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

def install (l h : State) (b : Bool) (east : Row) : Row := fun j =>
  if j<224 then inlet l h (j-224) else if j=224 then b else east (j-225)

theorem ready (l h : State) (b : Bool) (east : Row) : Open l h (install l h b east) := by
  intro j u
  rw [view,install,if_pos (by omega),show (224:Int)+j-224=j by omega]

theorem input (l h : State) (b : Bool) (east : Row) : install l h b east 224=b := by
  rw [install,if_neg (Int.lt_irrefl _),if_pos rfl]

theorem free (l h : State) (b : Bool) (east : Row) (j : Int) (u : 0≤j) :
    install l h b east (225+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show (225:Int)+j-225=j by omega]

theorem shared (a : Open l h x) (b : Open l h y) {j : Int} (u : j<224) : x j=y j := by
  have f := (a (j-224) (by omega)).trans (b (j-224) (by omega)).symm
  rwa [view,view,show (224:Int)+(j-224)=j by omega] at f

/-- After any earlier history a replacement starting at the single
contact site preserves the open port and all of its operating laws. -/
theorem replace (a : Open l h x) (e : ∀j<224,y j=x j) : Open l h y :=
  fun j v=>(e (224+j) (by omega)).trans (a j v)

theorem first (a : Open l h x) (dense : Bool) {t : Nat} (u : t<30420) :
    ¬mark dense x t := by
  have f := tail (l:=l) (h:=h) (y:=west l h) (send a)
  by_cases q : t<574
  · exact fun z=>Beacon.Long.gap z q (by omega) f.blank
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  have z := (face (loaded (short a))).blank
  rw [mark,Beacon.Long.shift,f.exact (by rw [←run_add];exact z) dense (by omega)]
  have v : ∀b,branch6 b≠5 := by decide +kernel
  exact fun e=>v _ e.1

theorem reports (a : Open l h x) (dense : Bool) (t : Nat) :
    mark dense x t ↔ ∃n,t=43416*n+46099 ∧
      reg l h (answer (x 224)) (read (run x 30420)) n=.ring := by
  by_cases p : t<30420
  · exact iff_of_false (first a dense p) (by rintro ⟨n,e,_⟩;omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [mark,Beacon.Long.shift]
  refine Iff.trans (monitor (short a) dense r) ?_
  exact exists_congr (fun n=>and_congr_left (fun _=>by omega))

def branch (l h : State) (b : Bool) := if b then h else l

theorem outgoing (a : Open l h x) : ReadyAt l h (run x 73836) (branch l h (x 224)) := by
  have f := turn (short a)
  have k (b c : Bool) : next l h (answer b) c=branch l h b := by cases b <;> rfl
  rw [←run_add,k] at f
  exact f

theorem back (a : Open l h x) (e : branch l h (x 224)=.ask) :
    Open l h (run x 86832) := by
  have f := outgoing a
  rw [e] at f
  have g := exposed f
  rw [←run_add] at g
  exact g

theorem one (a : Open l h x) (dense : Bool) {t : Nat} (f : t<89515) :
    mark dense x t ↔ x 224=true ∧ t=46099 := by
  rw [reports a]
  have e : answer (x 224)=.ring ↔ x 224=true := by cases x 224 <;> decide
  constructor
  · rintro ⟨n,t,z⟩
    rw [show n=0 by omega,reg,e] at z
    exact ⟨z,by omega⟩
  rintro ⟨g,t⟩
  exact ⟨0,by omega,e.mpr g⟩

end Rule30.TrackChime.Switchback
