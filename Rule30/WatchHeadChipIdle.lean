import Rule30.WatchHeadChip

/-! Every upper and lower joint of every waiting card, in all
fifteen phases. The upper pair is restricted only by its rail. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (beat drive belt Rail Quiet)

def catalog (k : Fin 9) : Card :=
  match k.val with
  | 0 => .op .hold false
  | 1 => .op .hold true
  | 2 => .op .invert false
  | 3 => .op .invert true
  | 4 => .op .equal false
  | 5 => .op .equal true
  | 6 => .op .both false
  | 7 => .op .both true
  | _ => .pace

theorem listed (P : Card → Prop) (f : ∀ i,P (catalog i)) : ∀ c,P c := by
  intro c
  cases c with
  | pace => exact f 8
  | op m d =>
    cases m <;> cases d
    · exact f 0
    · exact f 1
    · exact f 2
    · exact f 3
    · exact f 4
    · exact f 5
    · exact f 6
    · exact f 7

def fits (p v : Nat) : Bool :=
  (v.testBit 0 == beat p) && ((v.testBit 0 || v.testBit 1) == drive p)

theorem fits_iff {x : Row} {j : Int} {p n v : Nat}
    (h : Has x j n v) (w : 2≤n) : fits p v=true ↔ Rail x j p := by
  rw [fits,h 0 (by omega),h 1 (by omega)]
  simp only [Bool.and_eq_true,beq_iff_eq,Int.natCast_zero,Int.add_zero,Int.natCast_one,Rail]

theorem fits_add (p k v : Nat) : fits (p%15+k) v=fits (p+k) v := by
  rw [fits,fits,HeadLift.beatAdd,HeadLift.driveAdd]

theorem fits_mod (p v : Nat) : fits (p%15) v=fits p v := by
  simp only [fits,beat,drive,Nat.mod_mod]

set_option maxHeartbeats 2000000 in
theorem idleCheck (i : Fin 9) (r : Fin 15) :
    let c := catalog i
    let s := r.val
    fits (s+c.shift) (c.field s)=true ∧ ∀ v : Fin 4,fits s v.val=true →
      agree c.width (evolve (join 1 c.width (c.field s) v.val) 1) (c.field (s+1))=true := by
  decide +revert +kernel

theorem idle (c : Card) (s : Nat) :
    fits (s+c.shift) (c.field s)=true ∧ ∀ v : Fin 4,fits s v.val=true →
      agree c.width (evolve (join 1 c.width (c.field s) v.val) 1) (c.field (s+1))=true := by
  apply listed (fun a => fits (s+a.shift) (a.field s)=true ∧
      ∀ v : Fin 4,fits s v.val=true →
      agree a.width (evolve (join 1 a.width (a.field s) v.val) 1) (a.field (s+1))=true) _ c
  intro i
  have h := idleCheck i ⟨s%15,by omega⟩
  dsimp only at h
  rw [fits_add,Card.samePhase _ (p:=s%15) (r:=s) (by omega),
    Card.samePhase _ (p:=s%15+1) (r:=s+1) (by omega)] at h
  exact ⟨h.1,fun v e => h.2 v (by rw [fits_mod,e])⟩

theorem presentRail {x : Row} {j : Int} {s : Nat} {c : Card}
    (h : Has x j c.width (c.field s)) : Rail x j (s+c.shift) :=
  (fits_iff h (by have := c.widths;omega)).mp (idle c s).1

theorem waitOne {x : Row} {j : Int} {s : Nat} {c : Card}
    (h : Has x j c.width (c.field s)) (a : Rail x (j+↑c.width) s) :
    Has (frame x 1) j c.width (c.field (s+1)) := by
  let f (i : Nat) := x (j+↑c.width+↑i)
  let v : Fin 4 := ⟨pack f 2,pack_lt f 2⟩
  have p : Has x (j+↑c.width) 2 v.val := by
    intro k g
    simp [v,f,pack_bit,g]
  have e := (idle c s).2 v ((fits_iff p (Nat.le_refl _)).mpr a)
  exact (Quad.Glider.after (h.append p) 1 (m:=c.width) (by omega)).replace (Nat.le_refl _) e

end Rule30.HeadChip
