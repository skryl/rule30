import Rule30.FlareFirstResult

/-! Move the entire installation by one spatial period. The first alarm
date moves by exactly 286 ticks. This covers every possible change strictly
east of the four-cell Armed trigger at sites 9 through 12. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
open Center.Reverse (word)

def move (x : Row) : Row := fun i => x (i-143)

variable {x y : Row} {a z : Int} {t : Nat} {ms : Moves}

theorem commute (x : Row) (t : Nat) : run (move x) t=move (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,ih,Rule30.step,move,move,move,move,run,Rule30.step,
      show i-1-143=i-143-1 by omega,show i+1-143=i-143+1 by omega]

theorem Changed.moved (h : Changed x a (38+a)) :
    Changed (move x) (a+143) (38+(a+143)) := by
  constructor
  · intro i hi
    rw [move,h.1 _ (by omega)]
    exact same (by omega)
  rw [move,Int.add_sub_cancel,←same (i:=38+a) (j:=38+(a+143)) (by omega)]
  exact h.2

theorem long (h : Armed x (site 0)) : Armed (move x) (site 11) := by
  constructor
  · intro i hi
    rw [move,h.1 _ (by unfold site at *;omega)]
    exact same (by unfold site;omega)
  exact h.2

theorem shift (h : Armed x (site 0)) :
    first (move x) (t+286) ↔ first x t := by
  have e (j : Nat) : release (move x) (site 11) j ↔ release x (site 0) j := by
    unfold release
    rw [commute]
    rfl
  rw [(long h).exact,h.exact]
  simp only [onset,e,show flightTime 11=flightTime 0+286 by decide,
    ←Nat.add_assoc,Nat.add_right_cancel_iff]

theorem sameSlot (a : Int) : slot (a+143) = slot a := by
  apply Fin.ext
  unfold slot
  dsimp
  omega

theorem guaranteed (l : 13≤a) (e : paths (slot a).val=some (z,t,ms))
    (h : Changed x a (38+a)) :
    -6≤z ∧ z≤5 ∧ first x (2*a+z).toNat ∧
    Column.initialPair x (2*a+z-2).toNat ∧
    Column.Heartbeat.breaks x (2*a+z-1).toNat := by
  have b := fixed (a:=a+143) (by omega) (by rwa [sameSlot]) h.moved
  obtain ⟨f,g,q,_⟩ := b
  rw [show (2*(a+143)+z).toNat=(2*a+z).toNat+286 by omega,shift (h.arm l)] at q
  exact ⟨f,g,q,Due.pair (h.arm l) (z:=2*a+z) ⟨_,by omega,q⟩ (by omega)⟩

theorem pushed (h : Predictable a) (l : 13≤a) : Predictable (a+143) := by
  obtain ⟨i,b⟩ := h
  refine ⟨i+286,?_⟩
  intro y z
  let x : Row := fun j => y (j+143)
  have e : y=move x := by funext j; simp [move,x]
  have c : Changed x a (38+a) := by
    constructor
    · intro j hj
      unfold x
      rw [z.1 _ (by omega)]
      exact same (by omega)
    unfold x
    rw [same (j:=38+(a+143)) (by omega)]
    exact z.2
  rw [Column.time (z.arm (by omega)),e,show i+286+2=i+2+286 by omega,shift (c.arm l)]
  exact (Column.time (c.arm l)).mp (b x c)

theorem exact_range (l : 13≤a) :
    Predictable a ↔ (paths (slot a).val).isSome=true := by
  constructor
  · intro h
    have b := (classification (by omega : 56≤a+143)).mp (pushed h l)
    rwa [sameSlot] at b
  cases e : paths (slot a).val with
  | none => intro h;contradiction
  | some v =>
    obtain ⟨z,t,ms⟩ := v
    exact fun _ => ⟨(2*a+z-2).toNat,fun _ b => (guaranteed l e b).2.2.2.1⟩

theorem panelMove (a : Int) (w : Nat) (tail : Row) :
    panel (a+143) w (move tail) = move (panel a w tail) := by
  funext i
  simp only [move,panel,show (i-143<a)=(i<a+143) by apply propext;omega,
    show (i-143<a+44)=(i<a+143+44) by apply propext;omega,
    show i-143-a=i-(a+143) by omega,same (i:=38+(i-143)) (j:=38+i) (by omega)]

theorem at_pair (h : Armed x (site 0)) (g : Armed (move x) (site 0)) (j : Nat) :
    Column.initialPair (move x) (j+286) ↔ Column.initialPair x j := by
  rw [Column.time g,show j+286+2=j+2+286 by omega,shift h,Column.time h]

theorem neighbor (l : 13≤a) (d : paths (slot a).val=none) (tail : Row) :
    ∃ w : Nat, w<64 ∧
      let x := panel a w tail
      let y := panel a (w ^^^ 2) tail
      Changed x a (38+a) ∧ Changed y a (38+a) ∧ Adjacent x y a ∧
      ∃ i, Column.initialPair x i ∧ Column.Heartbeat.breaks x (i+1) ∧
        ∀ j, j<i+11 → ¬Column.initialPair y j := by
  have e := other (by omega : 56≤a+143) (by rwa [sameSlot]) (move tail)
  obtain ⟨w,v,c,b,_,i,q,_,z⟩ := e
  rw [panelMove] at c b q z
  have lower {x : Row} (h : Changed (move x) (a+143) (38+(a+143))) :
      Changed x a (38+a) := by
    constructor
    · intro j hj
      have u := h.1 (j+143) (by omega)
      rw [move,Int.add_sub_cancel] at u
      rw [u]
      exact same (by omega)
    have u := h.2
    rwa [move,Int.add_sub_cancel,same (i:=38+(a+143)) (j:=38+a) (by omega)] at u
  have f := (lower c).arm l
  have g := (lower b).arm l
  obtain ⟨k,_,h⟩ := ((long f).exact _).mp ((Column.time (c.arm (by omega))).mp q)
  unfold flightTime at h
  rw [show i=i-286+286 by omega,at_pair f (c.arm (by omega))] at q
  refine ⟨w,v,lower c,lower b,adjacent ..,i-286,q,(Column.Heartbeat.pair_time f).mpr q,?_⟩
  intro j hj u
  exact z (j+286) (by omega) ((at_pair g (b.arm (by omega)) j).mpr u)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
