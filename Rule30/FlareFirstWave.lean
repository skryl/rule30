import Rule30.CompassQueueFlareHeartbeat

/-! An earliest change against the period-143 medium. The eastern continuation is
unrestricted. Each accepted path follows a five-site band through both possible
new input bits on every tick until it joins the established Flare wave. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
open Center (word_bit)
open Center.Reverse (word short)

def Due (x : Row) (z : Int) := ∃ t : Nat, (t:Int)=z ∧ first x t

/-- At a freshly started installation p = 38 + a modulo 143.
Allow all eleven time translates at once. -/
def Aligned (a p : Int) := (p-a)%13=12

def Changed (x : Row) (a p : Int) := Base x a p ∧ x a ≠ bit p

variable {x : Row} {a p z : Int} {S t : Nat}

theorem Changed.arm (h : Changed x a (38+a)) (l : 13≤a) : Armed x (site 0) := by
  have b : ∀ i : Int, i<a → x i = bit (38+i) := by
    intro i hi
    rw [h.1 i hi,show 38+a+(i-a)=38+i by omega]
  have eq : site 0=9 := by decide
  rw [eq]
  refine ⟨fun i hi => ?_,?_⟩
  · rw [b i (by omega),show 47+(i-9)=38+i by omega]
  rw [word,word,word,word,word,b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega)]
  decide

theorem Due.pair (g : Armed x (site 0)) (h : Due x z) (l : 2≤z) :
    Column.initialPair x (z-2).toNat ∧ Column.Heartbeat.breaks x (z-1).toNat := by
  obtain ⟨j,e,b⟩ := h
  exact ⟨(Column.time g).mpr (by rwa [show (z-2).toNat+2=j by omega]),
    (Column.Heartbeat.first_miss g).mpr (by rwa [show (z-1).toNat+1=j by omega])⟩

theorem waveTime (h : Wave x (a+↑(t/2)) t) (g : Aligned a (phase t))
    (l : 2≤a) : Due x (2*a-↑(t%2)) := by
  let m := (a+↑(t/2)-9).toNat / 13
  have e : a+↑(t/2) = site m := by unfold Aligned phase at g; unfold site m; omega
  rw [e] at h
  have q := e
  unfold site at q
  exact ⟨flightTime m-t,by unfold flightTime; omega, h.signal (by unfold flightTime; omega)⟩

def starts (p : Int) : Nat := if bit p then 0x55555555 else 0xaaaaaaaa

theorem Changed.band (h : Changed x a p) : Band x a p 5 (starts p) := by
  have known : ∀ c : Bool, ∀ w : Fin 32, w.val.testBit 0 ≠ c →
      (if c then 0x55555555 else 0xaaaaaaaa : Nat).testBit w.val=true := by decide +kernel
  refine ⟨h.1, known (bit p) ⟨word x a 5,short ..⟩ ?_⟩
  simp only [word_bit _ _ (show 0<5 by decide),Int.natCast_zero,Int.add_zero]
  exact h.2

abbrev Moves := List (Bool × Nat)

def checks (p : Int) (S : Nat) (z : Int) (t : Nat) : Moves → Bool
  | [] => decide (p%143 = phase t%143 ∧ z = -↑(t%2) ∧
      ∀ v : Fin 32, S.testBit v.val = true → (flight (t%26)).testBit v.val=true)
  | (d,T)::ms => decide (Valid p d 5 S T) &&
      checks ((p+39-back d)%143) T (z-1+2*back d) t ms

theorem checked {ms : Moves} (e : checks p S z t ms=true)
    (b : Band x a p 5 S) (g : Aligned a p) (l : ↑ms.length+2≤a) :
    Due x (2*a+z) := by
  induction ms generalizing x a p S z with
  | nil =>
    rw [checks,decide_eq_true_eq] at e
    obtain ⟨r,rz,m⟩ := e
    have w : Wave x (a+↑(t/2)) t := by
      unfold Wave center
      rw [Int.add_sub_cancel]
      exact ⟨b.1.phase r,m ⟨word x a 5,short ..⟩ b.2⟩
    rw [rz,←Int.sub_eq_add_neg]
    exact waveTime w (by unfold Aligned at *;omega) (by omega)
  | cons hd ms ih =>
    obtain ⟨d,T⟩ := hd
    rw [checks,Bool.and_eq_true,decide_eq_true_eq] at e
    have u := (b.next e.1).phase (r:=(p+39-back d)%143) (by omega)
    have v : back d ≤ 1 := by cases d <;> decide
    simp only [List.length_cons] at l
    obtain ⟨k,eq,f⟩ := ih e.2 u (by unfold Aligned at *; omega) (by omega)
    refine ⟨1+k,by omega,first.shift (u:=1) (show first (run x 1) k from f) ?_⟩
    intro j hj
    rw [show j=0 by omega]
    exact b.1.quiet (by omega) g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
