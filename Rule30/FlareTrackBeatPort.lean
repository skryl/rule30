import Rule30.FlareFirstWave

/-! The same seven cells leave the west quiet at phase four and force a clock break at phase ten. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false
variable {x : Row} {m t i : Nat}

def station (m : Nat) : Int := 94+143*↑m

def installed (x : Row) (m : Nat) := Base x (station m) 132

/-- The identical spatial packet 0111101, in increasing site order. -/
def packet (x : Row) (m t : Nat) := word (run x t) (station m) 7=0x5e

/-- Two constraints per eleven ticks. The other nine values are free. -/
def clear (x : Row) (m t : Nat) :=
  (t%11=5 → run x t (station m)=false) ∧
  (t%11=10 → run x t (station m)=true)

theorem installed.armed (h : installed x m) : Armed x (site 0) := by
  have b : ∀ i : Int,i<13 → x i=bit (38+i) := by
    intro i hi
    rw [h i (by unfold station;omega)]
    exact same (by unfold station;omega)
  rw [show site 0=9 by decide]
  refine ⟨fun i hi => ?_,?_⟩
  · rw [b i (by omega),show 47+(i-9)=38+i by omega]
  rw [word,word,word,word,word,b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega)]
  decide

private theorem safe (q : clear x m t) :
    bit (132+39*↑t-1)=true ∨ run x t (station m)=bit (132+39*↑t) := by
  let j : Fin 11 := ⟨t%11,by omega⟩
  have a : ∀ i : Fin 11,bit (132+39*↑i.val-1)=true ∨
      (i.val=5 ∧ bit (132+39*↑i.val)=false) ∨
      (i.val=10 ∧ bit (132+39*↑i.val)=true) := by decide +kernel
  rw [same (j:=132+39*↑j.val-1) (by dsimp [j];omega),
    same (i:=132+39*↑t) (j:=132+39*↑j.val) (by dsimp [j];omega)]
  rcases a j with g|⟨f,g⟩|⟨f,g⟩
  · exact .inl g
  · exact .inr ((q.1 f).trans g.symm)
  exact .inr ((q.2 f).trans g.symm)

theorem waiting (h : installed x m) (b : ∀ i<t,clear x m i) :
    Base (run x t) (station m) (132+39*↑t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have p := (ih (fun i hi => b i (by omega))).next (d:=false) (.inr (safe (b t (by omega))))
    rw [show back false=0 by decide,Int.sub_zero,Int.sub_zero,
      show 132+39*(t:Int)+39=132+39*↑(t+1:Nat) by omega] at p
    exact p

theorem quiet (h : installed x m) (b : ∀ i<t,clear x m i) : ¬lit (run x t) :=
  (waiting h b).quiet (by unfold station;omega) (by unfold station;omega)

theorem packet.bits (f : packet x m t) :
    run x t (station m)=false ∧ run x t (station m+1)=true := by
  have low := congrArg (fun z : Nat => z.testBit 0) f
  have high := congrArg (fun z : Nat => z.testBit 1) f
  dsimp at low high
  rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at low
  rw [word_bit _ _ (by decide),Int.natCast_one] at high
  exact ⟨low,high⟩

theorem masked (f : packet x m t) (r : t%11=4)
    (h : installed x m) (b : ∀ i<t,clear x m i) :
    clear x m t ∧ clear x m (t+1) := by
  refine ⟨⟨fun g => by omega,fun g => by omega⟩,?_,fun g => by omega⟩
  intro _
  rw [run,Rule30.step,f.bits.1,f.bits.2,(waiting h b) _ (by omega),
    same (j:=132+39*4-1) (by omega)]
  decide

private def moves : First.Moves :=
  [(true,0x40404040),(true,0x800080),(false,0x1010100),(false,0x22002000),
   (true,0x80000800),(true,0x80008),(false,0x10100010),(false,0x40404040),
   (true,0x800080),(false,0x1010100),(false,0x11001000),(true,0x1001000),
   (true,0x2002000),(true,0x80000800),(true,0x40004)]

set_option maxHeartbeats 3000000 in
private theorem route : First.checks 93 0x44444444 (-4) 5 moves=true := by decide +kernel

theorem caught (f : packet x m t) (r : t%11=10)
    (h : installed x m) (b : ∀ i<t,clear x m i) :
    first x (t+184+286*m) := by
  have p : Band (run x t) (station m) 93 5 0x44444444 := by
    refine ⟨(waiting h b).phase (by omega),?_⟩
    have k : ∀ v : Fin 32,v.val.testBit 0=false → v.val.testBit 1=true →
        (0x44444444:Nat).testBit v.val=true := by decide +kernel
    exact k ⟨_,short (run x t) (station m) 5⟩ (by rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero];exact f.bits.1) (by rw [word_bit _ _ (by decide),Int.natCast_one];exact f.bits.2)
  obtain ⟨u,e,g⟩ := First.checked route p
    (by unfold First.Aligned station;omega)
    (by rw [show moves.length=15 by decide];unfold station;omega)
  rw [show t+184+286*m=t+u by unfold station at e;omega]
  exact g.shift (fun i hi => quiet h (fun j hj => b j (by omega)))

theorem detected (f : packet x m t) (r : t%11=10)
    (h : installed x m) (b : ∀ i<t,clear x m i) :
    Column.initialPair x (t+182+286*m) ∧ Column.Heartbeat.breaks x (t+183+286*m) := by
  have e := caught f r h b
  exact ⟨(Column.time h.armed).mpr (by rwa [show t+182+286*m+2=t+184+286*m by omega]),
    Column.Heartbeat.missing h.armed (by rwa [show t+183+286*m+1=t+184+286*m by omega])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
