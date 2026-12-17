import Rule30.PentaTollSwiftWakeDepthRelay

/-!
Arbitrarily high moving periods at a repeated stationary operation.
The western half returns after each tail turn. The ray through site 5
at turn k was in this common west d turns earlier, at site 5−69537d.
The next turn has the same earlier reading but its operand is reversed.
Thus for d=2^n one of these adjacent operations actually uses a moving
cell whose period exceeds 2^n. On the overflow branch it immediately
negates at the same site, returns and decides a fixed physical report.
The logical stationary state is still only a two-bit packet.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
open Switch
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {x : Row} {c : Bool} {w : List Bool} {n k : Nat}

def date (w : List Bool) (k : Nat) := 69537*(finish w+k)

private theorem same (w : List Bool) (k : Nat) :
    Toll.supply (Switch.program w) (finish w+k)=Toll.supply (Switch.program w) (finish w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,(Switch.periodic w (finish w+k) (by omega)).same,ih]

private theorem earlier (h : Switch.Ready x c w) (l : 2^n≤k) :
    Ruler.frame x (date w (k-2^n)) (ray 5 (date w k))=
      Toll.supply (Switch.program w) (finish w) (5-↑(69537*2^n:Nat)) := by
  have v := Nat.two_pow_pos n
  have a := (Switch.turn h (finish w+(k-2^n))).base (5-↑(69537*2^n:Nat)) (by omega)
  rw [same] at a
  rw [Ruler.frame,ray,date,date,
    show (5:Int)-↑(69537*(finish w+k):Nat)+↑(69537*(finish w+(k-2^n)):Nat)=
      5-↑(69537*2^n:Nat) by omega]
  exact a

private theorem missed (h : Switch.Ready x c w) (l : 2^n≤k)
    (b : ¬Cross x 5 (date w k) n) :
    run x (date w k) 5=Toll.supply (Switch.program w) (finish w) (5-↑(69537*2^n:Nat)) := by
  apply Classical.byContradiction
  intro g
  apply b
  refine ⟨date w (k-2^n),69537,by unfold date;omega,?_⟩
  rw [earlier h l]
  exact Ne.symm g

theorem crossingPair (h : Switch.Ready x c w) (l : 2^n≤k) :
    Cross x 5 (date w k) n ∨ Cross x 5 (date w (k+1)) n := by
  by_cases e : Cross x 5 (date w k) n
  · exact .inl e
  right
  apply Classical.byContradiction
  intro f
  have a := missed h l e
  have b := missed h (show 2^n≤k+1 by omega) f
  apply motion h (finish w+k) (by omega)
  rw [date,←Nat.add_assoc,Nat.mul_succ] at b
  exact b.trans a.symm

theorem localGate (h : Switch.Ready x c w) (v : high c w=true) (k : Nat) :
    let t := date w k
    let q := run x t 5
    run x t 4=true ∧ run x t 6=false ∧ run x (t+1) 5=(!q) ∧
    run x (t+69537) 5=run x (t+1) 5 ∧ run x (t+69537+1) 5=q ∧
    (Toll.plate.fires (run x (t+11235)) ↔ q=true) := by
  have a := Switch.turn h (finish w+k)
  have b := Switch.turn h (finish w+k+1)
  rw [Switch.active _ _ _ (by omega),v] at a
  rw [Switch.active _ _ _ (by omega),Switch.toggle _ _ (by omega),v,Nat.mul_succ] at b
  have zero (q : Bool) : (Five.packet (Key.burst.addr (q,true))).testBit 6=false := by
    cases q <;> decide +kernel
  obtain ⟨s,l,e,_,_⟩ := burstCells a
  obtain ⟨u,_,f,_,_⟩ := burstCells b
  dsimp only [date]
  rw [run_add x (69537*(finish w+k)) 1,run_add x (69537*(finish w+k)+69537) 1,
      e,f,u,s,Bool.and_true,Bool.and_true,Bool.not_not]
  refine ⟨l,(a.data 6 (by decide)).symm.trans (zero _),rfl,rfl,rfl,?_⟩
  rw [Switch.schedule h,v,Switch.phase,decide_eq_true_eq]
  unfold Switch.finish Switch.date Switch.time
  constructor
  · rintro ⟨_,m,t⟩
    omega
  intro p
  exact ⟨rfl,(k+1)/2,by omega⟩

theorem repeated (h : Switch.Ready x c w) (v : high c w=true) (n L : Nat) :
    ∃ t,L≤t ∧ Cross x 5 t n ∧ run x t 4=true ∧ run x t 6=false ∧
      run x (t+1) 5=(!run x t 5) ∧ run x (t+69537) 5=run x (t+1) 5 ∧
      run x (t+69537+1) 5=run x t 5 ∧
      (Toll.plate.fires (run x (t+11235)) ↔ run x t 5=true) := by
  have pos := Nat.two_pow_pos n
  rcases crossingPair h (show 2^n≤2^n+L by omega) with p|p
  · exact ⟨_,by unfold date;omega,p,localGate h v _⟩
  exact ⟨_,by unfold date;omega,p,localGate h v _⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
