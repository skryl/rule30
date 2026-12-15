import Rule30.DoubleTapeCascadeSync

/-! For any upper row and delay, prepare a finite patch with a stock
tail. At the prescribed time the entire half-row below the cut is
stock. A 010 in each target row synchronizes the one-tick inverse,
so this construction needs no infinite input or convergence choice. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

private def offset (t : Nat) : Int :=
  if t%5=0 then 0 else if t%5=1 then 15 else if t%5=2 then 30 else if t%5=3 then 52 else 87

private def rise (t : Nat) : Int := 101*↑(t/5:Nat)+offset t-11*t

def edge (c : Int) (t r : Nat) : Int :=
  c-(c+8)%101+rise t-101*(rise (t+r)/101+1)

theorem edge.next (c : Int) (t r : Nat) : edge c t (r+1)+2<edge c (t+1) r := by
  have step : rise t+2<rise (t+1) := by
    unfold rise offset
    split <;> repeat' first | omega | split
  unfold edge
  rw [show t+1+r=t+(r+1) by omega]
  omega

theorem edge.low (c : Int) (t r : Nat) : edge c t r<c := by
  induction r generalizing t with
  | zero => unfold edge;rw [Nat.add_zero];omega
  | succ r ih => have := edge.next c t r;have := ih (t+1);omega

theorem edge.size (c : Int) (r : Nat) : c-10*r-240≤edge c 0 r := by
  rw [edge,show rise 0=0 by decide,Nat.zero_add]
  unfold rise offset
  repeat' first | omega | split

private theorem edge.peak (c : Int) (t r : Nat) : Peak (stock (t+1)) (edge c t r) := by
  have p (j : Int) (h : (j+11*(↑t+1))%101=3+offset t) :
      Peak (stock (t+1)) j := by
    rw [Peak,stock,stock,stock,
      bit.same (j:=98+offset t) (by omega),
      bit.same (i:=95+(j+1)+11*↑(t+1:Nat)) (j:=99+offset t) (by omega),
      bit.same (i:=95+(j+2)+11*↑(t+1:Nat)) (j:=100+offset t) (by omega)]
    unfold offset
    repeat' first | decide | split
  apply p
  have bound : 0≤offset t ∧ offset t≤87 := by
    unfold offset
    repeat' first | decide | split
  rw [edge,rise]
  omega

private def ground (x : Row) (c : Int) (t : Nat) : Row :=
  fun i => if i<c then stock t i else x i

def rewind (x : Row) (c : Int) (t : Nat) : Nat → Row
  | 0 => ground x c t
  | r+1 => aim (ground x c t) (rewind (frame x 1) c (t+1) r)
      c 1 (c-edge c t (r+1)).toNat

theorem rewind.upper (x : Row) (c : Int) (t r : Nat) (i : Int) (hi : c≤i) :
    rewind x c t r i=x i := by
  cases r with
  | zero => exact if_neg (by omega)
  | succ r => rw [rewind,aim.outside _ _ _ _ _ _ (by omega),ground,if_neg (by omega)]

theorem rewind.lower (x : Row) (c : Int) (t r : Nat) (i : Int) (lo : i<edge c t r) :
    rewind x c t r i=stock t i := by
  have := edge.low c t r
  cases r with
  | zero => exact if_pos (by omega)
  | succ r => rw [rewind,aim.outside _ _ _ _ _ _ (by omega),ground,if_pos (by omega)]

theorem rewind.step (x : Row) (c : Int) (t r : Nat) :
    frame (rewind x c t (r+1)) 1=rewind (frame x 1) c (t+1) r := by
  let b := edge c t (r+1)
  have low := edge.low c (t+1) r
  have gap : b+2<edge c (t+1) r := edge.next _ _ _
  let y := rewind x c t (r+1)
  have inside (i : Int) (lo : b≤i) (hi : i<c) :
      frame y 1 i=rewind (frame x 1) c (t+1) r i := by
    unfold y
    rw [rewind,aim.correct _ _ _ _ _ _ (by unfold b at lo;omega) hi]
  have equal (i : Int) (lo : b≤i) (hi : i≤b+2) : frame y 1 i=stock (t+1) i := by
    rw [inside _ lo (by omega),rewind.lower _ _ _ _ _ (by omega)]
  have forced : Peak (frame y 1) b := by
    rw [Peak,equal _ (by omega) (by omega),equal _ (by omega) (by omega),
      equal _ (by omega) (by omega)]
    exact edge.peak _ _ _
  have pin : stock t b=true := by
    apply Peak.pin
    rw [phase]
    exact edge.peak _ _ _
  have same (k : Int) (lo : k≤b) : y k=stock t k := by
    by_cases e : k=b
    · rw [e,forced.pin,pin]
    exact rewind.lower _ _ _ _ _ (by change k<b;omega)
  funext i
  by_cases hi : c≤i
  · rw [rewind.upper _ _ _ _ _ hi,Ruler.same (rewind.upper x c t (r+1)) _ _ hi]
  by_cases lo : b≤i
  · exact inside _ lo (by omega)
  change frame y 1 i=_
  rw [rewind.lower _ _ _ _ _ (by omega),tick,stock.next,same _ (by omega),
    same _ (by omega)]
  by_cases next : i+1=b
  · rw [next,pin,Bool.true_or,Bool.true_or]
  rw [same _ (by omega)]

theorem rewind.done (x : Row) (c : Int) (t r : Nat) (i : Int) (lo : i<c) :
    frame (rewind x c t r) r i=stock (t+r) i := by
  induction r generalizing x t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact if_pos lo
  | succ r ih =>
    rw [Nat.add_comm r,add,Nat.add_comm 1,rewind.step,ih,show t+1+r=t+(r+1) by omega]

/-- Agreement of the output below a cut plus 2t input bits at the cut
determines the whole lower input. In particular the bit at c+2t is free. -/
theorem uniqueBand {x y : Row} {a c : Int} {t : Nat}
    (upper : ∀ i, c≤i → i<c+2*t → x i=y i)
    (lower : ∀ i, a≤i → i<c → frame x t i=frame y t i) :
    ∀ i, a≤i → i<c → x i=y i := by
  have go (d : Nat) (i : Int) (l : a≤i) (lo : c-d≤i) (hi : i<c+2*t) : x i=y i := by
    induction d generalizing i with
    | zero => exact upper _ (by omega) hi
    | succ d ih =>
      by_cases e : c≤i
      · exact upper _ e hi
      have a : frame (attach x y i (x i)) t i=frame x t i := by
        apply light_cone
        intro j l h
        by_cases eq : j=i
        · simp [attach,eq]
        rw [attach,if_pos (by omega),ih j (by omega) (by omega) (by omega)]
      rw [attach.response,lower i l (by omega)] at a
      exact (show ∀ u v w : Bool, (u ^^ (v ^^ w))=w → u=v by decide) _ _ _ a
  exact fun i l hi => go (c-i).toNat i l (by omega) (by omega)

theorem unique {x y : Row} {c : Int} {t : Nat}
    (upper : ∀ i, c≤i → i<c+2*t → x i=y i)
    (lower : ∀ i<c, frame x t i=frame y t i) :
    ∀ i<c, x i=y i :=
  fun i hi => uniqueBand (a:=i) upper (fun k _ => lower k) i (Int.le_refl _) hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
