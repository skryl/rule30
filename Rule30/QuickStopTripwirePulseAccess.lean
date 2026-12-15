import Rule30.QuickStopTripwirePulseCheck

/-! The same four sites work for all 22 launch phases.
At release only agreement to the west of the packet is needed. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def Packet (x : Row) := x 28=false ∧ x 29=true ∧ x 30=false ∧ x 31=true

def Receives (x y : Row) := (∀i : Int,i≤27 → y i=x i) ∧ Packet y

def put (x : Row) : Row := fun i =>
  if 28≤i ∧ i≤31 then decide (i=29 ∨ i=31) else x i

theorem puts (x : Row) : Receives x (put x) := by
  refine ⟨fun i h => by rw [put,if_neg (by omega)],?_⟩
  simp [Packet,put]

abbrev At (d t : Nat) (x : Row) := Ready (rail t) (frame d t) (move x)

variable {x y : Row} {t d k : Nat}

private theorem restore (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

theorem flow (h : At d t x) (a : d<5) (e : t+k≤duration d) :
    At d (t+k) (run x k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have u := ih (by omega)
    unfold At at u
    rw [←restore] at u
    have q := route ⟨d,a⟩ ⟨t+k,e⟩
    have g : move (run x (k+1))=step (move (run x k)) := by
      funext i
      simp only [move,run,step,show i-1+1=i+1-1 by omega]
    rw [At,g]
    exact u.tick q.1 (Nat.le_trans q.2 (by decide))

theorem startAt (a : Window.Shows x Window.normal) : At 0 0 x := by
  obtain ⟨b,e⟩ := Stop.append (low (move x)) 31
  rw [a.2] at e
  obtain ⟨w,l,d⟩ := startCheck b
  refine ⟨?_,⟨_,l⟩,by rw [w,d];exact e⟩
  intro i
  unfold move rail
  rw [show -(i:Int)-1= -↑(i+1:Nat) by omega,a.1]

theorem packet (h : Packet x) : pulse (low (move x))=10 := by
  obtain ⟨a,b,c,e⟩ := h
  have u : ∀i : Fin 4,
      ((low (move x)).testBit (28+i.val))=(10:Nat).testBit i.val := by
    rintro ⟨i,l⟩
    rw [location _ (by dsimp;omega),pins]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · exact a.trans (by decide +revert +kernel)
    · exact b.trans (by decide +revert +kernel)
    · exact c.trans (by decide +revert +kernel)
    exact e.trans (by decide +revert +kernel)
  have g : low (move x)/2^28%2^4=10%2^4 := by
    apply Twenty.equal_mod
    intro i l
    rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    exact u ⟨i,l⟩
  unfold pulse
  omega

theorem deposit (s : Receives x y) : low (move y)%2^32=send (low (move x)) := by
  have p : low (move y)%2^28=low (move x)%2^28 := by
    apply Twenty.equal_mod
    intro i l
    rw [location _ (by omega),location _ (by omega),pins,pins,s.1 _ (by omega)]
  have g := packet s.2
  unfold send pulse at *
  omega

theorem eligible (a : Window.Shows x Window.normal)
    (b : Window.Shows (run x 22) Window.normal) (l : t<22) :
    ¬Packet (run x t) ∧ ∀z,Receives (run x t) z → At 1 t z := by
  have u := flow (startAt a) (by decide) (k:=t) (by change 0+t≤22;omega)
  rw [Nat.zero_add] at u
  obtain ⟨i,e⟩ := u.2
  obtain ⟨w,g⟩ := access ⟨t,l⟩ i
  change (frame 0 t).width=32 at w
  rw [w] at e
  rcases g with ⟨q,v,f⟩|⟨r,q,v,f⟩
  · have m : At 4 t (run x t) := ⟨u.1,⟨_,v⟩,by rw [q,f];exact e⟩
    have k := flow m (by decide) (k:=22-t) (by change _≤22;omega)
    rw [←run_add,show t+(22-t)=22 by omega] at k
    obtain ⟨n,h⟩ := k.2
    obtain ⟨p,o⟩ := closed n
    rw [p] at h
    rw [←h,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 31≤32)),b.2] at o
    exact False.elim (o rfl)
  refine ⟨fun h => r ?_,fun z s => ⟨?_,⟨_,v⟩,?_⟩⟩
  · rw [←e,pulse,Nat.mod_mod]
    exact packet h
  · intro j
    rw [move,s.1 _ (by omega)]
    exact u.1 _
  rw [q,f,deposit s,←e,send,send,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 28≤32))]

end Rule30.Quick.Stop.Free.Tripwire.Pulse
