import Rule30.DoubleRelayFixedContact

/-!
Exact transfer slots in the larger layout. Each active group still
takes five consecutive instructions of thirteen ticks each. Unused
groups contribute waits between the active stretches.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At flow)

variable {m i a n : Nat} {x : Row} {b q : Bool} {bs : Bits} {k : Part} {es : Tape}

def Active (m : Nat) (x : Row) (k : Part) (q : Bool) :=
  ∀ i<k.steps,Live m (k.during q i) (run x (13*i))

theorem active (h : At m x (k.block++es) q) (g : Fit k.rest es) : Active m x k q := by
  intro i l
  have v := consume (m:=m) (x:=x) (q:=q) (ds:=k.block.take i)
    (rs:=k.block.drop i++es) (by rw [←List.append_assoc,List.take_append_drop];exact h)
  rw [List.length_take,k.length,Nat.min_eq_left (by omega)] at v
  exact .active l ⟨_,v,g.prefix _⟩

theorem debit (h : At m x (schedule (b::bs)) q) (e : a+n=value bs) (l : i<n) :
    Active m (run x (65*i)) (.debit (a+i) (n-i) b) q := by
  have u := bound bs
  have w := spend (ds:=unit) rfl unitBit (n:=cap bs.length) (i:=i)
    (rs:=tail b++rest bs) h (by omega)
  rw [show cap bs.length-i=cap bs.length-i-1+1 by omega,copies] at w
  rw [show n-i=n-i-1+1 by omega]
  apply active (es:=copies unit (cap bs.length-i-1) (tail b++rest bs)) w
  change Fit (bank (a+i+1) (n-i-1) b) _
  rw [bank,show a+i+1+(n-i-1)=value bs by omega,slice]
  exact Fit.fit ((pad bs).prefix _) unitBit (by omega)

theorem remainder (h : At m x (schedule (b::bs)) q) :
    Active m (run x (65*cap bs.length)) (.debit (value bs) 0 b) q := by
  have u := spend (ds:=unit) rfl unitBit (n:=cap bs.length) (i:=cap bs.length)
    (rs:=tail b++rest bs) h (Nat.le_refl _)
  rw [Nat.sub_self,copies] at u
  apply active u
  change Fit (Part.arrive (value bs)).tape _
  rw [Part.landing];exact pad bs

theorem nextFit (bs : Bits) (p : 0<value bs) : Fit (front (value bs)) (schedule bs) := by
  cases bs with
  | nil => rw [value] at p;omega
  | cons b bs =>
    rw [front,(tailValue b bs).1,(tailValue b bs).2,schedule,slice,slice]
    exact Fit.fit ((pad bs).prefix _) unitBit (bound _)

theorem credit (h : At m x (rest bs) q) (l : i<value bs) :
    Active m (run x (65*i)) (.credit (value bs-i-1) i) q := by
  have u := bound bs
  have w := spend (ds:=back) rfl backBit (n:=cap bs.length) (i:=i)
    (rs:=schedule bs) h (by omega)
  rw [show cap bs.length-i=cap bs.length-i-1+1 by omega,copies] at w
  apply active (es:=copies back (cap bs.length-i-1) (schedule bs)) w
  have e (r : Nat) : (Part.credit r i).rest=copies back r (front (r+1+i)) := by
    cases r with
    | zero =>
      change slice ((i+1)/2) (Wire.low (i+1)) (levels (0+(i+1)/2))=front (1+i)
      rw [Nat.zero_add,Nat.add_comm 1];rfl
    | succ r =>
      change copies back (r+1) (front (r+1+(i+1)))=_
      rw [show r+1+(i+1)=r+1+1+i by omega]
  rw [e,show value bs-i-1+1+i=value bs by omega]
  exact Fit.fit (nextFit bs (by omega)) backBit (by omega)

theorem entered (h : At m x (rest bs) q) :
    Live m ⟨.scan,value bs,q.toNat⟩ x := by
  rw [←Part.transfer]
  apply start
  rw [Part.landing]
  exact ⟨_,h,pad bs⟩

theorem restart (h : At m x (schedule bs) q) (p : 0<value bs) :
    Live m (begin 0 (sum (value bs) q)) x := by
  have r : Padded m x (Part.debit 0 (value bs/2) (Wire.low (value bs))).tape q := by
    rw [Part.tape,Nat.zero_add];exact ⟨_,h,nextFit bs p⟩
  have v := start r
  rwa [Part.start,Part.half] at v

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
