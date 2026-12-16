import Rule30.WatchHeadCanalTwinGateRailReturn

/-! The unedited program supplies both data bits. The two columns
of the diagnostic truth table correspond to two possible edit
times at one site, independent of the input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Meter.Thirteen
open Two (Data)
open Line (ports)
set_option Elab.async false

variable {x e : Row} {p : Data} {t n k : Nat}

theorem delayed (e : Row) (n : Nat) (l : (ports p).2=false) (u : t%13=9) :
    run (row p e n) t 430=false ∧
    Line.Answers (change (row p e n) t) true (t+1369) := by
  have b : run (row p e n) t 430=false := ((fixedQuiet e n l t).phase (u:=9) u) 21
  obtain ⟨g,f⟩ := opened e n l u
  let j := (t+1369)/13-1
  have z : Cycle.date j+5=t+1369 := by unfold Cycle.date j;omega
  let y := change (row p e n) t
  have a : Fire (y (Cycle.date j+5)) := by rw [z];exact ⟨g.1,g.now.2⟩
  have d : ∀i<Cycle.date j+5,y i (-3)=Meter.Thirteen.beat 3 i :=
    fun i r => rhythm e p n t (fun k w => f k (by omega : k<t+1369)) 3
  have c : ∀i,y (Cycle.date j+5+i)=run (y (Cycle.date j+5)) i := by
    intro i
    rw [z,Nat.add_assoc]
    exact (edited _ _).2.2.2 (1369+i) |>.trans (by rw [run_add,←(edited _ _).2.2.2])
  have m := (Cycle.fromZero d a c).2.2.2
  rw [show Cycle.date j+13=t+1369+8 by omega] at m
  exact ⟨b,iff_of_true ⟨_,m.2.2.2.1⟩ rfl,fun _ => ⟨g,⟨g.now,f⟩,m⟩,fun r => by contradiction⟩

theorem opposite (p : Data) (e : Row) (n : Nat) (a : Bool) :
    let x := row p e n
    let t := instant n a
    Line.Edited x (change x t) t 430 ∧
    Line.Answers (change x t) (!(ports p).2) (t+1369) := by
  refine ⟨edited _ _,?_⟩
  cases f : (ports p).2
  · exact (delayed e n f (t:=instant n a) (by unfold instant;omega)).2
  have d := canceled e n f a
  have u (i : Nat) : change (row p e n) (instant n a) i (-3)=Meter.Thirteen.beat 3 i :=
    rhythm e p n _ (fun k _ => d k) 3
  exact ⟨iff_of_false (fun ⟨i,r⟩ => Cycle.dormant (fun k _ => u k) r) Bool.false_ne_true,
    fun q => False.elim (Bool.false_ne_true q),
    fun _ i => ⟨u i,d i,Cycle.dormant (fun k _ => u k)⟩⟩

theorem result (p : Data) (e : Row) (n : Nat) :
    let x := row p e n
    Correct (Line.localView (run x) (n+1)) (ports p) ∧
    (∀a,run x (instant n a) 430=level p a) ∧
    Line.Answers (run x) (ports p).2 (3432+13*(ports p).1.toNat+1677*n) ∧
    ((∃i,Cycle.alarm (run x) i) ↔ Split.halt (ports p)) ∧
    ∀a,((∃i,Cycle.alarm (change x (instant n a)) i) ↔ ¬Split.halt (ports p)) := by
  obtain ⟨r,b,g⟩ := Line.genuine p (pad e) (n+1)
  rw [show 1755+13*(ports p).1.toNat+1677*(n+1)=3432+13*(ports p).1.toNat+1677*n
      by omega] at b
  exact ⟨r,fixed p e n,b,g,fun a => (opposite p e n a).2.1.trans (by simp [Split.outcome])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
