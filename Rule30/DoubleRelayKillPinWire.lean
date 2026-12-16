import Rule30.DoubleRelayKillPinPort

/-!
The raw choice between labels zero and two can feed a separate
receiver. Nine cells just west of the choice are fixed. Three
specific cells and an arbitrary continuation behind them turn
the choice into a guarded bit over that continuation in eight ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Spur
open Two.Feedback Control Rule30.Packet Routing Routing.Op
set_option Elab.async false

def link : Op := ⟨8,12,598,7⟩
private def cut : Op := ⟨4,8,37,4⟩

theorem safe : link.Safe := by constructor <;> decide +kernel
private theorem safeCut : cut.Safe := by constructor <;> decide +kernel

/-- Supply for the ten-command table at its normal packet boundary. -/
def load (y : Row) : Row := fun i => cut.turn (link.load y) (i-1)

def Ready (r y : Row) : Prop := LeftEq (shift r (-303)) (link.load y) ∧ r (-302)=true

variable {x y z r : Row} {q : State} {g : State → State} {b : Bool} {n : Nat}

theorem preserve (h : Pins x n y) : Pins (load x) (3+n) (load y) := by
  have f : Pins (link.load x) (12+n) (link.load y) := Op.preserve safe h
  intro i lo hi
  change run (link.load x) 4 (i-1+4-8)=run (link.load y) 4 (i-1+4-8)
  exact light_cone (fun j a d => f j (by omega) (by omega))

set_option maxHeartbeats 6000000 in
private theorem fixed (k : Five.Maps.Key) (s : Five.State) (b : Bool)
    (h : Five.Maps.applyKey k s=encode (act b)) :
    11≤Key.space k s ∧ agree 11 (Key.data k s) (if b then 1610 else 1098)=true :=
  by decide +revert +kernel

private theorem keys (u : Five.Maps.Program) (y : Row) :
    Dense.load (Five.Device.keys u).tape y=Five.Maps.load u y := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    rw [Five.Device.keys,Five.Device.seq,Five.Device.tape_append,ih]
    rfl

theorem near (h : (table g).device.Live (port x 41) y (label q)) (a : g q=act b) :
    Has (run x 659) (-312) 11 (if b then 1610 else 1098) := by
  let u := Five.Maps.compile (fun s => encode (g (label s)))
  have l : u.length=5 := Five.Maps.width _
  obtain ⟨k,e⟩ := List.length_eq_one_iff.mp (show (u.drop 4).length=1 by rw [List.length_drop,l])
  have t : u=u.take 4++[k] := by rw [←e,List.take_append_drop]
  change (Five.Device.keys u).Live _ _ _ at h
  rw [t,Five.Device.Live,keys] at h
  have p := Five.Maps.Live.execute (u:=u.take 4) (v:=[k]) (y:=y) h
  have m : Five.Maps.applyKey k (Five.Maps.eval (u.take 4) (label q))=encode (act b) := by
    change Five.Maps.eval [k] _=_
    rw [←Five.Maps.compose,←t]
    unfold u
    rw [Five.Maps.compiler,unlabel,a]
  obtain ⟨f,v⟩ := fixed _ _ _ m
  have w := (Key.openPacket p).replace f v
  rw [show (u.take 4).length=4 by rw [List.length_take,l];rfl,←Recurrent.frame_add,
    at533,Three.Cards.recurrent_after,Three.Cards.run_after,Five.Guarded.after_after,
    Five.Guarded.after_after] at w
  intro i hi
  rw [w i hi,Five.Guarded.after,shift,Ruler.frame]
  apply congrArg (run x 659)
  omega

private theorem accept (h : Has r (-312) 11 (if b then 1610 else 1098))
    (l : LeftEq (shift (run r 4) (-308)) (load y)) :
    Ready r y ∧ r (-303)=b := by
  have a : r (-302)=true ∧ r (-303)=b := by
    rw [←show (if b then 1610 else 1098 : Nat).testBit 10=r (-302) from h 10 (by decide),
      ←show (if b then 1610 else 1098 : Nat).testBit 9=r (-303) from h 9 (by decide)]
    cases b <;> decide
  have u : cut.Present (shift r (-303)) := by
    intro i hi
    have e : ∀ j : Fin 8, (37:Nat).testBit j.val=
        (if b then 1610 else 1098 : Nat).testBit (j.val+1) := by cases b <;> decide +kernel
    change (37:Nat).testBit i=r (-(8:Int)+i+ -303)
    rw [show (37:Nat).testBit i=_ from e ⟨i,hi⟩]
    change (if b then 1610 else 1098 : Nat).testBit (i+1)=_
    rw [h _ (by change i<8 at hi;omega)]
    congr 1; omega
  have v : cut.Present (link.load y) := by
    intro i hi
    have e : ∀ j : Fin 8, (37:Nat).testBit j.val=(598:Nat).testBit (j.val+4) :=
      by decide +kernel
    have f : Has (link.load y) (-12) 12 598 := (Op.ready safe y).1
    change (37:Nat).testBit i=link.load y (-(8:Int)+i)
    rw [show (37:Nat).testBit i=_ from e ⟨i,hi⟩]
    change (598:Nat).testBit (i+4)=_
    rw [f _ (by change i<8 at hi;omega)]
    congr 1; omega
  have w : LeftEq (cut.turn (shift r (-303))) (cut.turn (link.load y)) := by
    intro j hj
    by_cases c : j= -1
    · subst j
      have e := h.after (m:=3) 4 (by decide) 0 (by decide)
      have f : Has (link.load y) (-12) 12 598 := (Op.ready safe y).1
      have n := f.after (m:=4) 4 (by decide) 3 (by decide)
      change run (fun i => r (i-303)) 4 (-5)=run (link.load y) 4 (-5)
      rw [Recurrent.translate]
      exact e.symm.trans ((show (evolve (if b then 1610 else 1098) 4).testBit 0=
        (evolve 598 4).testBit 3 by cases b <;> decide).trans n)
    have m := l (j+1) (by omega)
    change run (fun i => r (i-303)) 4 (j+4-8)=_
    rw [Recurrent.translate,show j+4-8-303=j+1+ -308 by omega]
    rwa [shift,load,Int.add_sub_cancel] at m
  exact ⟨⟨fun i hi => Op.recover safeCut u v (w.pins (-i).toNat) i (by omega) hi,a.1⟩,a.2⟩

theorem tableReady (h : (table g).device.Live (port x 41) (load y) (label q)) (a : g q=act b) :
    Ready (run x 659) y ∧ run x 659 (-303)=b := by
  apply accept (near h a)
  have p := (table g).device.run h
  rw [show (table g).device.tape.length=10 from Five.Device.cost_map _,
    at533,Three.Cards.recurrent_after,Five.Guarded.after_after] at p
  rw [←run_add]
  intro i hi
  have w := p.base i hi
  rw [Five.Guarded.after,shift,Ruler.frame] at w
  rw [shift,←w]
  apply congrArg (run x 663)
  omega

private theorem pass (b : Bool) :
    ∀ i : Fin (2^link.reach),link.gate 2 (b.toNat+2) (b.toNat+2) i.val=true :=
  by decide +revert +kernel

/-- The continuation uses only the western half-line, the contact and its high guard. -/
theorem Ready.send (h : Ready r y) :
    LeftEq (shift (run r 8) (-307)) y ∧ run r 8 (-307)=r (-303) ∧ run r 8 (-306)=true := by
  obtain ⟨u,w⟩ := Op.readied safe h.1
  have f : Has (shift r (-303)) 0 2 ((r (-303)).toNat+2) := by
    intro i hi
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · change (Bool.toNat (r (-303))+2).testBit 0=r (-303)
      cases r (-303) <;> decide
    change (Bool.toNat (r (-303))+2).testBit 1=r (-302)
    rw [h.2];cases r (-303) <;> decide
  have t := Op.act safe u f (pass _)
  have eq : link.turn (shift r (-303))=shift (run r 8) (-307) := by
    funext j
    change run (fun i => r (i-303)) 8 (j+8-12)=run r 8 (j+ -307)
    rw [Recurrent.translate,show j+8-12-303=j+ -307 by omega]
  rw [eq] at t w
  have l : ((r (-303)).toNat+2).testBit 0=r (-303) := by cases r (-303) <;> decide
  have m : ((r (-303)).toNat+2).testBit 1=true := by cases r (-303) <;> decide
  exact ⟨w,(t 0 (by decide)).symm.trans l,(t 1 (by decide)).symm.trans m⟩

theorem Ready.other (h : Ready r y) (l : ∀ j< -303,z j=r j) (s : z (-302)=true) :
    Ready z y := ⟨fun i hi => (l (i+ -303) (by omega)).trans (h.1 i hi),s⟩

theorem Ready.changed (h : Ready r y) : Ready (toggle r) y :=
  h.other (fun _ hi => if_neg (by omega)) (by rw [toggle,Recurrent.toggle,if_neg (by decide),h.2])

/-- Two short copies advance twelve ticks and four sites west.
This synchronizes the downstream return with an ordinary 27-turn loop. -/
def pad : Op := ⟨6,8,55,5⟩
def sync (y : Row) := pad.load (pad.load y)

theorem protectedPad : pad.Safe := by constructor <;> decide +kernel
theorem syncPins (h : Pins x n y) : Pins (sync x) (8+(8+n)) (sync y) :=
  Op.preserve protectedPad (Op.preserve protectedPad h)

private theorem forward (b : Bool) :
    ∀ i : Fin (2^pad.reach),pad.gate 2 (b.toNat+2) (b.toNat+2) i.val=true :=
  by decide +revert +kernel

private theorem copy {j : Int} (l : LeftEq (shift x j) (pad.load y)) (g : x (j+1)=true) :
    LeftEq (shift (run x 6) (j-2)) y ∧
    run x 6 (j-2)=x j ∧ run x 6 (j-2+1)=true := by
  obtain ⟨u,w⟩ := Op.readied protectedPad l
  have f : Has (shift x j) 0 2 ((x j).toNat+2) := by
    intro i hi
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · rw [shift,show (0:Int)+↑(0:Nat)+j=j by omega]
      cases x j <;> decide
    rw [shift,show (0:Int)+↑(1:Nat)+j=j+1 by omega,g]
    cases x j <;> decide
  have t := Op.act protectedPad u f (forward _)
  have eq : pad.turn (shift x j)=shift (run x 6) (j-2) := by
    funext i
    rw [Op.turn,show shift x j=(fun i => x (i- -j)) by funext k;simp [shift],Recurrent.translate,shift]
    congr 1
    change i+↑(6:Nat)-↑(8:Nat)- -j=i+(j-2)
    omega
  rw [eq] at t w
  have a := t 0 (by decide)
  have b := t 1 (by decide)
  rw [shift,show (0:Int)+↑(0:Nat)+(j-2)=j-2 by omega] at a
  rw [shift,show (0:Int)+↑(1:Nat)+(j-2)=j-2+1 by omega] at b
  have c : ((x j).toNat+2).testBit 0=x j := by cases x j <;> decide
  have d : ((x j).toNat+2).testBit 1=true := by cases x j <;> decide
  exact ⟨w,a.symm.trans c,b.symm.trans d⟩

theorem Ready.align (h : Ready r (sync y)) :
    LeftEq (shift (run r 20) (-311)) y ∧
    run r 20 (-311)=r (-303) ∧ run r 20 (-310)=true := by
  obtain ⟨u,a,g⟩ := h.send
  obtain ⟨v,b,f⟩ := copy (y:=pad.load y) u g
  obtain ⟨w,c,d⟩ := copy v f
  rw [←run_add,←run_add] at w c d
  rw [←run_add] at b
  exact ⟨w,c.trans (b.trans a),d⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Spur
