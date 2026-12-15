import Target

private theorem endpoints (i k : ℕ) (hi : 1 ≤ i) :
    fibBlock i k + Nat.fib (i-1) * Nat.fib i = Nat.fib (i+k-1) * Nat.fib (i+k) := by
  induction k with
  | zero => simp [fibBlock]
  | succ k ih =>
    have h : i+k-1+1 = i+k := by omega
    have h' : i+k-1+2 = i+(k+1) := by omega
    have recur : Nat.fib (i+(k+1)) = Nat.fib (i+k) + Nat.fib (i+k-1) := by
      simpa only [h, h', Nat.add_comm] using (Nat.fib_add_two (n := i+k-1))
    rw [show fibBlock i (k+1) = fibBlock i k + Nat.fib (i+k)^2 by
      simp only [fibBlock, Finset.sum_range_succ]]
    rw [show i+(k+1)-1 = i+k by omega, recur]
    calc
      _ = (fibBlock i k + Nat.fib (i-1) * Nat.fib i) + Nat.fib (i+k)^2 := by ac_rfl
      _ = _ := by rw [ih]; ring

private def fibStep : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]

private theorem fibStep_pos (n : ℕ) :
    fibStep^(n+1) = !![Nat.fib (n+2), Nat.fib (n+1); Nat.fib (n+1), Nat.fib n] := by
  induction n with
  | zero => simp [fibStep]
  | succ n ih =>
    rw [pow_succ, ih, fibStep, Matrix.mul_fin_two]
    simp only [mul_one, mul_zero, add_zero]
    rw [Nat.fib_add_two (n:=n+1), Nat.fib_add_two (n:=n)]
    simp only [add_comm]

private theorem fifth_entry (x y : ℕ) :
    (!![x+y,y;y,x] ^ (5 : ℕ)) (0 : Fin 2) (1 : Fin 2) =
      5*y*(x^4 + 2*x^3*y + 4*x^2*y^2 + 3*x*y^3 + y^4) := by
  simp only [show (5 : ℕ) = 4+1 from rfl, pow_succ, pow_zero, one_mul, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private theorem mul_five_dvd_fib (n : ℕ) (hn : 0 < n) :
    5 * Nat.fib n ∣ Nat.fib (5*n) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let x := Nat.fib v
  let y := Nat.fib (v+1)
  have hs : fibStep^(v+1) = !![x+y,y;y,x] := by
    rw [fibStep_pos, Nat.fib_add_two (n:=v)]
  have he : Nat.fib (5*(v+1)) = (!![x+y,y;y,x] ^ (5 : ℕ)) (0 : Fin 2) (1 : Fin 2) := by
    have hpos : 0 < 5*(v+1) := by omega
    have hm := fibStep_pos (5*(v+1)-1)
    rw [show 5*(v+1)-1+1 = 5*(v+1) by omega] at hm
    calc
      Nat.fib (5*(v+1)) = (fibStep^(5*(v+1))) (0 : Fin 2) (1 : Fin 2) :=
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M 0 1) hm).symm
      _ = _ := by rw [Nat.mul_comm 5, pow_mul, hs]
  rw [he, fifth_entry]
  exact dvd_mul_right _ _

private theorem five_power_dvd_fib (a : ℕ) : 5^a ∣ Nat.fib (5^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ']
    exact (Nat.mul_dvd_mul_left 5 ih).trans (mul_five_dvd_fib _ (by positivity))

theorem wishpool_solution : wishpool_target_prop := by
  intro a
  refine ⟨Nat.succ_le_of_lt (by positivity), 1, le_rfl, ?_⟩
  have eq : fibBlock 1 (5^a) = Nat.fib ((5 : ℕ)^a) * Nat.fib (1+(5 : ℕ)^a) := by
    have h := endpoints 1 (5^a) le_rfl
    rw [Nat.add_sub_cancel_left] at h
    simpa using h
  rw [eq]
  exact (five_power_dvd_fib a).trans (dvd_mul_right _ _)
