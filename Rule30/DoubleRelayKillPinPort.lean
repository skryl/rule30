import Rule30.DoubleRelayKillPin

/-!
Every output of every five-state table passes the same contact.
Only labels zero and two are eligible for the direct toggle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Two.Feedback Control Rule30.Packet
set_option Elab.async false

private theorem keys (u : Five.Maps.Program) (y : Row) :
    Dense.load (Five.Device.keys u).tape y=Five.Maps.load u y := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    rw [Five.Device.keys,Five.Device.seq,Five.Device.tape_append,ih]
    rfl

private theorem moveRow (x : Row) (j : Int) (n : Nat) :
    run (shift x j) n=shift (run x n) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [run,ih,Rule30.step,shift,shift,shift,shift,run,Rule30.step]
    congr 2 <;> omega

private theorem positioned (x : Row) :
    run (Recurrent.frame (Recurrent.frame (port x 41) 8) 1) 9=shift (run x 659) (-302) := by
  rw [←Recurrent.frame_add,at533,Three.Cards.recurrent_after,Three.Cards.run_after,
    Five.Guarded.after_after,Five.Guarded.after_after]
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,shift]
  apply congrArg (run x 659)
  omega

private theorem last (f : Five.State → Five.State) :
    ∃ (v : Five.Maps.Program) (k : Five.Maps.Key), Five.Maps.compile f=v++[k] ∧ v.length=4 := by
  let u := Five.Maps.compile f
  have h : u.length=5 := Five.Maps.width f
  have v : (u.drop 4).length=1 := by rw [List.length_drop,h]
  obtain ⟨k,e⟩ := List.length_eq_one_iff.mp v
  exact ⟨u.take 4,k,by rw [←e,List.take_append_drop],by rw [List.length_take,h];rfl⟩

variable {x y : Row} {q : State} {g : State → State} {b : Bool}

private theorem before (h : (table g).device.Live (port x 41) y (label q)) :
    ∃ k s, Five.Maps.Live (Recurrent.frame (port x 41) 8) [k] y s ∧
      Five.Maps.applyKey k s=encode (g q) := by
  obtain ⟨v,k,t,l⟩ := last (fun s => encode (g (label s)))
  rw [table,Five.Device.map,t] at h
  unfold Five.Device.Live at h
  rw [keys] at h
  have a := Five.Maps.Live.execute (u:=v) (v:=[k]) (y:=y) h
  rw [l] at a
  refine ⟨k,_,a,?_⟩
  change Five.Maps.eval [k] (Five.Maps.eval v (label q))=_
  rw [←Five.Maps.compose,←t,Five.Maps.compiler,unlabel]

theorem tableRaw (h : (table g).device.Live (port x 41) y (label q)) :
    run x 659 (-300)=decide (g q≠0) ∧ run x 661 (-301)=decide (g q=2) := by
  obtain ⟨k,s,p,e⟩ := before h
  obtain ⟨a,v⟩ := Key.raw p
  have same (u : State) :
      decide (encode u≠encode 0)=decide (u≠0) ∧ decide (encode u=encode 2)=decide (u=2) :=
    by decide +revert +kernel
  rw [e,(same _).1,positioned] at a
  rw [e,(same _).2,positioned,moveRow,←run_add] at v
  exact ⟨a,v⟩

theorem tableGate (h : (table g).device.Live (port x 41) y (label q)) (l : g q=act b) :
    run x 659 (-303)=b ∧ run (toggle (run x 659)) 2 (-301)=(!b) ∧
      Has (shift (run (toggle (run x 659)) 4) (-308)) 0 8 (Five.packet (encode (act (!b)))) := by
  obtain ⟨k,s,p,e⟩ := before h
  rw [l] at e
  obtain ⟨a,v,w⟩ := Key.gate p e
  have u (r : Row) : Recurrent.toggle (shift r (-302)) (-1)=shift (toggle r) (-302) := by
    funext j
    simp only [Recurrent.toggle,shift,toggle,show (j+ -302= -303)=(j= -1) by apply propext;omega]
  rw [positioned] at a
  rw [positioned,u,moveRow] at v w
  refine ⟨a,v,?_⟩
  intro j hj
  rw [w _ hj,shift,shift]
  apply congrArg (run (toggle (run x 659)) 4)
  omega

theorem one (x : Row) (j : Int) : toggle x j≠x j ↔ j= -303 := Recurrent.toggle_one _ _ _

theorem west (x : Row) (n : Nat) (j : Int) (l : j+n< -303) :
    run (toggle x) n j=run x n j := by
  induction n generalizing j with
  | zero => rw [run,run,toggle,Recurrent.toggle,if_neg (by omega)]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

variable {f : Flow.Commands} {i : Nat}

theorem raw (h : Flow.Gate f i x q) :
    run x 6562 (-300)=decide (f i q≠0) ∧ run x 6564 (-301)=decide (f i q=2) := by
  have g := h.arrival
  have v := Loop.released (p:=Flow.script f (i+1)) g.prepared g.2
  rw [show Flow.script f (i+1)=table (f i) by rfl] at v
  rw [show 6562=5903+659 by decide,show 6564=5903+661 by decide,
    run_add,run_add x 5903 661]
  exact tableRaw v

theorem gate (h : Flow.Gate f i x q) (a : f i q=act b) :
    run x 6562 (-303)=b ∧ run (toggle (run x 6562)) 2 (-301)=(!b) ∧
      Flow.Gate f (i+1) (run (toggle (run x 6562)) 4) (act (!b)) := by
  have g := h.arrival
  have v := Loop.released (p:=Flow.script f (i+1)) g.prepared g.2
  rw [show Flow.script f (i+1)=table (f i) by rfl] at v
  obtain ⟨l,t,u⟩ := tableGate v a
  rw [←run_add] at l t u
  refine ⟨l,t,?_,u⟩
  intro j hj
  rw [shift,west _ _ _ (by omega),←run_add]
  exact h.next.base j hj

theorem startRaw (f : Flow.Commands) (q : State) :
    let x := Flow.install f q
    run x 659 (-300)=decide (q≠0) ∧ run x 661 (-301)=decide (q=2) := by
  have h := Stream.start (Flow.board f) q
  exact tableRaw (g:=id) (Loop.released (p:=Flow.board f 0) h.prepared h.2)

theorem startGate (f : Flow.Commands) (b : Bool) :
    let x := Flow.install f (act b)
    run x 659 (-303)=b ∧ run (toggle (run x 659)) 2 (-301)=(!b) ∧
      Flow.Gate f 0 (run (toggle (run x 659)) 4) (act (!b)) := by
  have h := Stream.start (Flow.board f) (act b)
  have v := Loop.released (p:=Flow.board f 0) h.prepared h.2
  obtain ⟨l,t,u⟩ := tableGate (g:=id) (b:=b) v rfl
  refine ⟨l,t,?_,u⟩
  intro j hj
  rw [shift,west _ _ _ (by omega),←run_add]
  exact (Flow.start f (act b)).base j hj

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
