import Rule30.HiddenTileCurtainReading

/-!
At every reached comparison the complete packet for each sign is
present. For fixed continuation, changing that sign replaces just
its packet in the exposed patch. The initial encoding of a later
comparison still passes through the inverses of earlier stages.
-/
namespace Rule30.HiddenTile.Curtain
open Restart (Bits)
open Balance (block)

def dock (n : Nat) := entry (size n)-132*↑(budget n)
def slot (n r : Nat) := dock n-8280*↑(r+1)
def shift (n : Nat) : Int := 116*↑(budget n)-68

variable {x y z : Row} {k m : Nat} {u v w : Bits} {b : Bool}

theorem reach (k : Nat) (w : Bits) :
    dock w.length+shift w.length=Balance.launch k w.length ∧
    port k w.length+shift w.length=Balance.port k w.length ∧
    dock w.length≤entry (size w.length) := by
  unfold dock entry top size shift port time Balance.launch Balance.port Balance.time
  omega

theorem inner {pad rest tail : List Pace.Piece} {d : Int} (p : Pace.Cold x d 0 ((pad++rest)++tail))
    (phase : Pace.offset pad%17=0) :
    Pace.Cold x (d-↑(Pace.width pad)) 0 (rest++tail) := by
  rw [List.append_assoc] at p
  exact p.endOf.phase_eq (by rw [Nat.zero_add];exact phase)

theorem outer {pad rest tail : List Pace.Piece} {d : Int} (p : Pace.Cold x d 0 ((pad++rest)++tail)) :
    Pace.Cold x d 0 pad := by
  rw [List.append_assoc] at p
  exact trim p

theorem middleData {pad : List Pace.Piece} (p : Printed y (size w.length)
    ((pad++Balance.part w (17*k))++Balance.tail)) (l : Pace.width pad=132*budget w.length)
    (q : Pace.offset pad%17=0) :
    Pace.Cold y (dock w.length) 0 (Balance.pieces k w) := by
  have f := inner p.1 q
  rw [l,show entry (size w.length)-
    ↑(132*budget w.length)=dock w.length by unfold dock;omega] at f
  exact f

theorem Linked.data (a : Linked x k w) (i : Int)
    (lo : port k w.length≤i) (hi : i<dock w.length) :
    x i=(Balance.code k).row w (i+shift w.length) := by
  obtain ⟨y,p,e⟩ := a
  rw [pieces,line,part] at p
  have f := middleData p (padded _).1 (padded _).2.2
  have g := (Balance.installed k w).1
  rw [←List.append_nil (Balance.pieces k w)] at f g
  have s := reach k w
  have q := (Balance.layout k w).2
  have h := (Balance.strip f (i-(dock w.length-↑(Pace.width (Balance.pieces k w)))).toNat
    (by omega)).trans (Balance.strip g _ (by omega)).symm
  rw [show dock w.length-↑(Pace.width (Balance.pieces k w))+
       ↑(i-(dock w.length-↑(Pace.width (Balance.pieces k w)))).toNat=i by omega,
      show Balance.launch k w.length-↑(Pace.width (Balance.pieces k w))+
       ↑(i-(dock w.length-↑(Pace.width (Balance.pieces k w)))).toNat=i+shift w.length by omega] at h
  rw [e _ lo,h,Balance.encoded,Balance.board,if_neg (by omega)]

theorem places (k : Nat) (u v : Bits) (b : Bool) :
    let n := (u++b::v).length
    port k n≤slot n u.length ∧ slot n u.length+8280≤dock n ∧
      slot n u.length+shift n=Balance.position k n (u.length+1) := by
  dsimp only
  unfold port time slot dock entry top size shift Balance.position Balance.launch
    Balance.port Balance.time
  rw [List.length_append,List.length_cons]
  omega

theorem Ready.packet (a : Ready x k (u++b::v) m y) :
    Strip x (slot (u++b::v).length u.length) 8280 (block b) := by
  have p := places k u v b
  intro i hi
  rw [a.high.data _ (by omega) (by omega),show slot (u++b::v).length u.length+↑i+
    shift (u++b::v).length=Balance.position k (u++b::v).length (u.length+1)+↑i by omega]
  exact Balance.packet k u v b i hi

theorem topData {pad : List Pace.Piece} (p : Printed x (size w.length)
    ((pad++Balance.part w (17*k))++Balance.tail)) (l : Pace.width pad=132*budget w.length)
    (i : Int) (lo : dock w.length≤i) (hi : i<top (size w.length)) :
    x i=copy (size w.length) pad i := by
  have g := printed (size w.length) pad
  by_cases e : entry (size w.length)≤i
  · have a := (p.2 (i-entry (size w.length)).toNat (by unfold entry;omega)).trans
      (g.2 _ (by unfold entry;omega)).symm
    rwa [show entry (size w.length)+↑(i-entry (size w.length)).toNat=i by omega] at a
  have c := outer p.1
  apply prefixEq c g.1 _ _ (by omega)
  rw [l]
  unfold dock at lo
  omega

theorem cap (p : Printed x (size w.length) (pieces k w)) (i : Int)
    (lo : dock w.length≤i) (hi : i<top (size w.length)) :
    x i=copy (size w.length) (padding w.length) i := by
  rw [pieces,line,part] at p
  exact topData p (padded _).1 i lo hi

theorem replace (a : Ready x k (u++b::v) m y) (r : Ready z k (u++false::v) m y)
    (i : Int) (hi : i<top (size (u++b::v).length)) :
    let j := slot (u++b::v).length u.length
    x i=if j≤i ∧ i<j+8280 then (block b).testBit (i-j).toNat else z i := by
  dsimp only
  have e : (u++false::v).length=(u++b::v).length := by simp
  have p := places k u v b
  by_cases l : i<port k (u++b::v).length
  · rw [if_neg (by omega),a i hi,r i (by rw [e];exact hi),plant,plant,e,if_pos l,if_pos l]
  by_cases h : i<dock (u++b::v).length
  · have s := Balance.replace k u v b (i+shift (u++b::v).length)
    dsimp only at s
    rw [←p.2.2,show i+shift (u++b::v).length-
          (slot (u++b::v).length u.length+shift (u++b::v).length)=
        i-slot (u++b::v).length u.length by omega] at s
    rw [a.high.data _ (by omega) h,r.high.data _ (by rw [e];omega)
      (by rw [e];exact h),e,s]
    split <;> split <;> first | rfl | omega
  rw [if_neg (by omega),a i hi,r i (by rw [e];exact hi),plant,plant,
    if_neg l,if_neg (by rw [e];exact l)]
  rw [cap (printed _ _) _ (by omega) hi,cap (printed _ _) _ (by rw [e];omega)
    (by rw [e];exact hi),e]

def first (k : Nat) (rs : List Query) := code (fun w => ⟨w,k⟩::rs)

theorem exposed (k : Nat) (rs : List Query) (w : Bits) :
    Ready ((first k rs).row w) k w (width rs) (chain rs) :=
  ready (a:=⟨w,k⟩) (initial (fun w => ⟨w,k⟩::rs) w)

theorem exterior (jobs : Bits → List Query) (w : Bits) (i : Int)
    (l : 0≤top (width (jobs w))) (h : top (width (jobs w))≤i) :
    (code jobs).row w i=Station.code.right.read (i-top (width (jobs w))).toNat := by
  rw [Encoding.row]
  simp only [code,Restart.install,List.length_ofFn]
  unfold Restart.base
  rw [if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem east (k : Nat) (rs : List Query) (w : Bits) (i : Int)
    (h : top (size w.length)≤i) :
    (first k rs).row w i=Station.code.right.read (i-top (size w.length)).toNat :=
  exterior (fun w => ⟨w,k⟩::rs) w i (by change 0≤top (size w.length);unfold top size;omega) h

theorem independent (k : Nat) (rs : List Query) (u v : Bits) (b : Bool) (i : Int) :
    let j := slot (u++b::v).length u.length
    (first k rs).row (u++b::v) i=
      if j≤i ∧ i<j+8280 then (block b).testBit (i-j).toNat
      else (first k rs).row (u++false::v) i := by
  dsimp only
  by_cases hi : i<top (size (u++b::v).length)
  · exact replace (exposed _ _ _) (exposed _ _ _) i hi
  have e : (u++false::v).length=(u++b::v).length := by simp
  have p := places k u v b
  have r := (reach k (u++b::v)).2.2
  unfold entry at r
  rw [if_neg (by omega),east _ _ _ _ (by omega),east _ _ _ _ (by rw [e];omega),e]

end Rule30.HiddenTile.Curtain
