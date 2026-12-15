import Rule30.QuickStopTripwireWindowFlow

/-! The packet preserves the current write, changes the next one
and forces the first occurrence of 11101 exactly 76 ticks later. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

def Commands (y : Nat → Row) :=
  ∀k<6, state (pins (y (11*k)))=visible k ∧
    (k=0 → select (pins (y (11*k)))=.eleven) ∧
    (k=2 → select (pins (y (11*k)))=.ten)

def Fired (y : Nat → Row) (t : Nat) :=
  event y t ∧ idle t=false ∧ ∀i<t, ¬event y i ∧ y i 3=idle i

def Release (y : Nat → Row) (a : Nat) :=
  Commands (fun t => y (a+t)) ∧ Fired y (a+76)

variable {y : Nat → Row} {m : Fin 6} {a : Nat}

theorem commands (h : Shows (y 0) (packet m)) (f : Follows y true) : Commands y := by
  intro k l
  obtain ⟨i,e⟩ := (flow h.ready f (t:=11*k) (by change 11*k≤76;omega)).2
  obtain ⟨p,s,u,v⟩ := tape ⟨k,l⟩ i
  obtain ⟨d,r⟩ := exactPins _ p e
  have g : state (pins (y (11*k)))=visible k := d.trans s
  refine ⟨g,fun z => ?_,fun z => ?_⟩
  · have q := r.trans (u z)
    rw [target,g,z] at q
    rw [z];exact q
  have q := r.trans (v z)
  rw [target,g,z] at q
  rw [z];exact q

theorem signal (h : Shows (y 0) (packet m)) (f : Follows y true) (t : Nat) (l : t≤76) :
    y t 3=if t=76 then true else idle t := by
  obtain ⟨i,e⟩ := (flow h.ready f (t:=t) l).2
  obtain ⟨w,v⟩ := rhythm ⟨t,by omega⟩ i
  change 4≤(frame true t).width at w
  rw [←e,←Agree.truncate _ _ 3 w,location _ (by decide)] at v
  exact v

private theorem quiet {t : Nat} (h : ∀i≤t,y i 3=idle i) : ¬event y t := by
  rintro ⟨l,r,s,two,u,v⟩
  rw [h _ (by omega)] at r s two u v
  have p : ∀i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by decide +kernel
  have g := p ⟨(t-4)%11,by omega⟩
  simp only [idle,Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at g
  exact g ⟨r,s,two,u,v⟩

theorem release (d : a%11=0) (u : ∀t<a,y t 3=idle t)
    (h : Shows (y a) (packet m)) (f : Follows (fun t => y (a+t)) true) :
    Release y a := by
  have s := signal h f
  have r (t : Nat) : idle (a+t)=idle t := by
    unfold idle;rw [show (a+t)%11=t%11 by omega]
  have e (i : Nat) (l : i<a+76) : y i 3=idle i := by
    by_cases k : i<a
    · exact u i k
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
    rw [r,s _ (by omega),if_neg (by omega)]
  refine ⟨commands h f,?_,by rw [r];decide,
    fun i l => ⟨quiet (fun t b => e _ (by omega)),e _ l⟩⟩
  rw [event,show a+76-4=a+72 by omega,show a+76-3=a+73 by omega,
    show a+76-2=a+74 by omega,show a+76-1=a+75 by omega,
    s 72 (by decide),s 73 (by decide),s 74 (by decide),s 75 (by decide),s 76 (by decide)]
  exact ⟨by omega,by decide⟩

end Rule30.Quick.Stop.Free.Tripwire.Window
