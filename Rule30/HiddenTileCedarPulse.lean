import Rule30.HiddenTileCedarGate

/-! The selector first reads one optional inversion. A warm-up
under the Pine clock provides enough extra width to follow
the generated head through the entire storage interval. -/
namespace Rule30.HiddenTile.Cedar
open Turn (Prefix)
open Pine (Band Below put lay)
open Fir (view view_under view_run)
open Restart (under)

def template (h : Int) (y : Row) : Row := fun i =>
  if i<h-4321 then under Pine.clock h 4321 (Fir.tail h y) i
  else Mast.row guard (i-h)

def prepare (j : Int) (c : Bool) (y : Row) :=
  put j c (lay (j-1) 6800 (Spruce.push (j-6801) 1834 (template (j-8689) y)))

def Entry (x : Row) (j : Int) (s c : Bool) (y : Row) :=
  x j=s ∧ Below x j (prepare j c y)

theorem grouped (u : Prefix) (n : Nat) :
    extend u n=Spruce.grow u 0 (14*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,Spruce.combine,Nat.zero_add,←ih,extend]

variable {x y : Row} {s c : Bool} {j : Int}

theorem Entry.lift (g : Entry x j s c y) :
    Below (run x 8635) (j-8635) (template (j-8689) y) ∧
    Strip (run x 8635) (j-8635) 4286 (pulse (s ^^ c)) := by
  have z := g.2
  rw [prepare] at z
  have p : Band (step x) (j-1) (1,(s ^^ c).toNat) := by
    intro i l
    change i<1 at l
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,z.emit g.1]
    cases s <;> cases c <;> decide
  obtain ⟨a,b⟩ := Pine.walk z.restore p
  have u := Pine.train_eq (s ^^ c) 400
  rw [show 17*400=6800 by decide] at u
  rw [show j-1-↑(6800:Nat)=j-6801 by omega] at a b
  rw [←u] at b
  have r := Spruce.travel a b
  have e := grouped (Pine.train (s ^^ c) 400) 131
  rw [show 14*131=1834 by decide] at e
  rw [←e,show j-6801-↑(1834:Nat)=j-8635 by omega] at r
  rw [show (8635:Nat)=1+6800+1834 by rfl,run_add,run_add]
  exact ⟨r.1,Strip.trim r.2 (verified _).1 (verified _).2⟩

theorem high (s : Bool) (i : Int) (l : 54≤i) :
    Mast.row (seed s) i=(pulse s).testBit (i-54).toNat := by
  rw [Mast.row,if_neg (by omega),seed,Nat.testBit_two_pow_mul_add _
    (show guard<2^54 by decide),if_neg (by omega),show i.toNat-54=(i-54).toNat by omega]

theorem low (s : Bool) (i : Int) (l : i<54) :
    Mast.row (seed s) i=Mast.row guard i := by
  rw [Mast.row,Mast.row]
  split
  · rfl
  rw [seed,Nat.testBit_two_pow_mul_add _ (show guard<2^54 by decide),if_pos (by omega)]

theorem Entry.ready (g : Entry x j s c y) :
    Ready (view (run x 8635) (j-8689)) (s ^^ c) (view y (j-8689)) := by
  obtain ⟨l,r⟩ := g.lift
  intro i hi
  rw [view,source]
  by_cases e : i<54
  · rw [l _ (by omega),template,low _ _ e,Pine.underView,view_under,Int.add_zero,view]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega),show j-8689+i-(j-8689)=i by omega]
  rw [if_neg (by omega),high _ _ (by omega),
    show j-8689+i=j-8635+↑(i-54).toNat by omega]
  exact r _ (by omega)

theorem Entry.output (g : Entry x j s c y) :
    run x 12958 (j-8688)=(s ^^ c) ∧ Below (run x 12958) (j-8688) y := by
  have w := g.ready.output
  rw [view_run,←run_add] at w
  constructor
  · simpa only [view,show j-8689+1=j-8688 by omega] using w.1
  intro i hi
  have z := w.2 (i-(j-8689)) (by omega)
  simpa only [view,show j-8689+(i-(j-8689))=i by omega] using z

theorem Ready.window (g : Ready x s y) : Spruce.Window (view x 709) s := by
  intro i l
  rw [view,g _ (by omega),source,if_neg (by omega),Mast.row,if_neg (by omega),
    ←Cedar.window,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight,show ((709:Int)+(0+↑i)).toNat=709+i by omega]

end Rule30.HiddenTile.Cedar
