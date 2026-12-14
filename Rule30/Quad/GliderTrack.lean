import Rule30.Quad.GliderFold

/-! A fixed periodic track carries either computed bit forever.
A crossing consumes 562 rays in 424 ticks. The pulse moves 138
physical sites to the left per crossing. -/
namespace Rule30.Quad.Glider.Courier
open Packet Plan.Packed Ruler

def tile (r : Nat) := evolve (join 1 562 word (evolve (Hidden.code false) 3)) (r%46)

def slot (j : Int) (i : Nat) := j-562*(↑i+1)

def Track (x : Row) (j : Int) (r : Nat) :=
  ∀ i : Nat, Has x (slot j i) 562 (tile (r+36*i))

def road (r : Nat) (j : Int) :=
  let i := (-1-j).toNat/562
  (tile (r+36*i)).testBit (j-slot 0 i).toNat

variable {x : Row} {j : Int} {r s t : Nat} {q : Bool}

theorem tile_eq (h : r%46=s%46) : tile r=tile s := by unfold tile;rw [h]

set_option maxRecDepth 12000 in
private theorem tileCheck (i : Fin 46) :
    agree 2 (tile i.val) (rail (39+i.val))=true ∧
    agree 562 (update 1 (join 1 562 (tile i.val) (rail (3+i.val))))
      (tile (i.val+1))=true := by
  decide +revert +kernel

theorem tile_edge (h : Has x j 562 (tile r)) : Has x j 2 (rail (39+r)) := by
  apply h.replace (by decide)
  have a := (tileCheck ⟨r%46,Nat.mod_lt _ (by decide)⟩).1
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod] using a

theorem move (h : Has x j 562 (tile r)) (e : Has x (j+562) 2 (rail (3+r))) :
    Has (frame x 1) j 562 (tile (r+1)) := by
  apply (after (h.append e) 1 (m:=562) (by decide)).replace (Nat.le_refl _)
  have a := (tileCheck ⟨r%46,Nat.mod_lt _ (by decide)⟩).2
  simpa only [tile,rail,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod,evolve] using a

theorem road_period (r : Nat) (j : Int) (h : j<0) : road r (j-12926)=road r j := by
  have idx : (-1-(j-12926)).toNat/562=(-1-j).toNat/562+23 := by omega
  let i := (-1-j).toNat/562
  rw [road,road,idx]
  rw [tile_eq (r:=r+36*(i+23)) (s:=r+36*i) (by omega),
    show j-12926-slot 0 (i+23)=j-slot 0 i by unfold slot;omega]

theorem Track.of_road (h : ∀ k<j,x k=road r (k-j)) : Track x j r := by
  intro i a ha
  rw [h _ (by unfold slot;omega),road,
    show (-1-(slot j i+↑a-j)).toNat/562=i by unfold slot;omega]
  rw [show (slot j i+↑a-j-slot 0 i).toNat=a by unfold slot;omega]

theorem Track.read (h : Track x j r) (k : Int) (hk : k<j) : x k=road r (k-j) := by
  let i := (-1-(k-j)).toNat/562
  have a : (k-j-slot 0 i).toNat<562 := by unfold slot i;omega
  have y := h i _ a
  rw [show slot j i+↑(k-j-slot 0 i).toNat=k by unfold slot i;omega] at y
  exact y.symm

theorem Track.align (h : Track x j r) (e : r%46=s%46) : Track x j s := by
  intro i
  rw [tile_eq (s:=r+36*i) (by rw [Nat.add_mod s,Nat.add_mod r,e])]
  exact h i

theorem Track.rest (h : Track x j r) : Track x (j-562) (r+36) := by
  intro i
  rw [show slot (j-562) i=slot j (i+1) by unfold slot;omega,
    show r+36+36*i=r+36*(i+1) by omega]
  exact h (i+1)

theorem Track.tick (h : Track x j r) (k : Has x j 2 (rail (3+r))) :
    Track (frame x 1) j (r+1) := by
  intro i
  rw [show r+1+36*i=r+36*i+1 by omega]
  apply move (h i)
  cases i with
  | zero =>
    rw [show slot j 0+562=j by unfold slot;omega,show r+36*0=r by omega]
    exact k
  | succ i =>
    rw [show slot j (i+1)+562=slot j i by unfold slot;omega,
      show 3+(r+36*(i+1))=39+(r+36*i) by omega]
    exact tile_edge (h i)

theorem Track.follow (h : Track x j r) (k : Quiet x j (3+r) t) :
    Track (frame x t) j (r+t) := by
  induction t with
  | zero => rwa [origin,Nat.add_zero]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun s hs => k s (by omega))).tick
    rw [←Nat.add_assoc]
    exact k _ (by omega)

theorem Track.pass (h : Track x j 0) (k : Port x j q) :
    (∀ t≤424,Track (frame x t) (j-562) (36+t)) ∧ Port (frame x 424) (j-562) q := by
  have a := h 0
  rw [show slot j 0=j-562 by unfold slot;omega] at a
  have v : Has x (j-562) 562 word := a.replace (Nat.le_refl _) (by decide +kernel)
  have e : Has x (j-562+562) 46 (mark q) := by rw [Int.sub_add_cancel];exact k
  obtain ⟨u,y⟩ := transmit v e
  exact ⟨fun t ht => h.rest.follow (fun i hi => u _ (by omega)),y⟩

theorem Track.send (h : Track x j 0) (k : Port x j q) (i : Nat) :
    Track (frame x (424*i)) (j-562*↑i) 0 ∧ Port (frame x (424*i)) (j-562*↑i) q := by
  induction i with
  | zero =>
    simpa only [Nat.mul_zero,origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using And.intro h k
  | succ i ih =>
    have r := ih.1.pass ih.2
    rw [show 424*(i+1)=424*i+424 by omega,add,
      show j-562*↑(i+1:Nat)=j-562*↑i-562 by omega]
    exact ⟨(r.1 424 (Nat.le_refl _)).align (by decide),r.2⟩

theorem Track.physical (h : Track x j 0) (k : Port x j q) (i : Nat) :
    run x (424*i) (j+45-138*↑i)=q := by
  have a := (h.send k i).2.bit
  rw [frame,show j-562*↑i+45+↑(424*i:Nat)=j+45-138*↑i by omega] at a
  exact a

end Rule30.Quad.Glider.Courier
