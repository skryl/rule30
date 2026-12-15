import Rule30.WatchHeadCanalEastFlight

/-! Apply the bound to actual Queue command histories and a
standard finite encoding. A marked empty appendant has an even
stronger restriction, through the whole deletion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
open Fast (Clock)
open Compass.Pulse (Word)
open CTS (Program)

variable {x y : Row} {b r : Int} {l d j k u : Nat} {c : Clock} {v w : Word} {p : Program}

theorem clock (e : Encoding) (q : c.x=e.row w) :
    Tail c.x (e.start w) e.left.bits.length := q.symm ▸ periodic e w

theorem launchAt (g : Age.Run p c 0 k u) (h : c.E=launch 0 w) :
    c.E+u=launch (3*k) (Age.current p w k) := by
  rw [h]
  exact g.edge h

theorem expires (e : Encoding) (q : c.x=e.row w) (g : Age.Run p c 0 k u)
    (h : c.E=launch 0 w) (z : Age.current p w k≠[]) (v : position c (3*k) u≤r) :
    c.P*2^(3*k)≤scope c (e.start w) e.left.bits.length r 0 :=
  (clock e q).expires (launchAt g h) z (by simpa using v)

theorem escape (e : Encoding) (q : c.x=e.row w) (h : c.E=launch 0 w) (p : Program)
    (r : Int) (d : Nat) :
    ∃ K, ∀ k≥K, ∀ u, Age.Run p c 0 k u → Age.current p w k≠[] →
      r+↑d<position c (3*k) u ∧ ¬Responds (run c.x (c.P*u)) (position c (3*k) u) r d := by
  obtain ⟨m,a⟩ := (clock e q).escape r d
  exact ⟨m,fun k i u f z => a (3*k) (by omega) u _ (launchAt f h) z⟩

theorem noRenewal (e : Encoding) (q : c.x=e.row w) (h : c.E=launch 0 w) (p : Program)
    (r : Int) :
    ¬∀ K, ∃ k≥K, ∃ u, Age.Run p c 0 k u ∧ Age.current p w k≠[] ∧ position c (3*k) u≤r := by
  obtain ⟨m,a⟩ := escape e q h p r 0
  intro f
  obtain ⟨k,i,u,g,z,v⟩ := f m
  have := (a k i u g z).1
  omega

theorem Tail.deletion (g : Tail c.x b l) (a : c.E+u=launch j (true::v))
    (h : production p j true=[]) (z : scope c b l r 0<c.P*2^j) :
    r+↑(c.P*cost p j true v:Nat)<position c j u ∧
    ¬Responds (run c.x (c.P*u)) (position c j u) r (c.P*cost p j true v) := by
  have d : 6≤body (true::v) := by rw [body];simp
  have f := g.balance a (by omega)
  have := Nat.mul_le_mul_left (c.P*2^j) (by omega : 3≤body (true::v)-3)
  have e : cost p j true v=2^j := by rw [cost,h,body,Nat.mul_zero,Nat.add_zero];rfl
  have m : r+↑(c.P*cost p j true v:Nat)<position c j u := by
    unfold scope at z
    rw [e]
    omega
  exact ⟨m,fun f => Int.not_le_of_gt m f.reach⟩

theorem markedDeletion (e : Encoding) (q : c.x=e.row w) (h : c.E=launch 0 w)
    {a : Plan.Target} (g : Age.Run a.prog c 0 k u)
    (m : c.Mark a.prog.size a.mark.val (c.row u))
    (h0 : a.prog.rules a.mark=[]) (z : scope c (e.start w) e.left.bits.length r 0<c.P*2^(3*k)) :
    ∃ v, Age.current a.prog w k=true::v ∧
      ¬Responds (run c.x (c.P*u)) (position c (3*k) u) r
        (c.P*cost a.prog (3*k) true v) := by
  have s := g.endState (c.start h)
  have b := (c.mark (p:=a) s).mpr m
  have t : (Age.current a.prog w k).head?=some true := b.2
  obtain ⟨v,f⟩ : ∃ v, Age.current a.prog w k=true::v := by
    cases y : Age.current a.prog w k with
    | nil => rw [y] at t;contradiction
    | cons x v =>
      rw [y] at t
      exact ⟨v,congrArg (fun z => z::v) (Option.some.inj t)⟩
  have l := launchAt g h
  rw [f] at l
  have c0 : (iterateSource CTS.next (CTS.initial a.prog w) k).phase=phase a.prog (3*k) := by
    obtain ⟨j,d,r⟩ := s
    change c.E+u=launch j (Age.current a.prog w k) at r
    rw [f] at r
    have j0 : j=3*k := Fast.position (congrArg (fun n => n%2^(Fast.precision (3*k)
      (true::v))) (r.symm.trans l))
    rw [←j0,d]
  have v0 : production a.prog (3*k) true=[] := by rw [production,if_pos rfl,←c0,b.1,h0]
  exact ⟨v,f,((clock e q).deletion l v0 z).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
